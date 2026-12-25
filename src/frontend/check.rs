//! Lower the explicit graph in source order, before a batch or board exists.
//! A resolved name carries its original node index, observation and level.

use super::parser::{Domain as Declaration, Expr, ExprKind, Source, Spanned, Stmt};
use super::{CompiledService, Diagnostic, Domain, LocatedNode, MAX_VERIFY, Output, Role, Span};
use crate::contract::{CostMode, Observation, Projection};
use crate::evolution::{Cost, GraphPolicy};
use crate::graph::{InfoClass, MAX_NODES, MAX_OUTPUTS, wire::GraphNode};
use crate::proof::MAX_WIDTH;
use crate::spread::THRESHOLD;
use std::collections::BTreeMap;

const MAX_DIAGNOSTICS: usize = 16;
const REVIEW: Observation = Observation::SpreadFlag(THRESHOLD);

#[derive(Default)]
struct Errors(Vec<Diagnostic>);

impl Errors {
    fn report(&mut self, diagnostic: Diagnostic) {
        if self.0.len() < MAX_DIAGNOSTICS {
            self.0.push(diagnostic);
        }
    }
}

struct Recipient<'a> {
    declaration: &'a Declaration,
    disclosed: InfoClass,
    first: Option<Output>,
    posts: usize,
}

// Keep the policy decision independent of source-span formatting. The
// checker must still diagnose disclosure and exhaustion simultaneously.
struct Emission {
    combined: InfoClass,
    permitted: bool,
    over_quota: bool,
}

fn classify(
    previous: InfoClass,
    obs: Observation,
    ceiling: Observation,
    role: Role,
    posts: usize,
    quota: usize,
) -> Emission {
    let combined = previous.join(InfoClass::of(obs));
    let yard = role == Role::Yard;
    Emission {
        combined,
        permitted: combined.is_within(InfoClass::of(ceiling)) && (!yard || obs == REVIEW),
        over_quota: yard && posts >= quota.min(1),
    }
}

impl Recipient<'_> {
    fn domain(self) -> Domain {
        Domain {
            ceiling: InfoClass::of(self.declaration.observe.value),
            quota: self.declaration.quota.value,
            span: self.declaration.name.span,
        }
    }

    // Keep checking both dimensions of the attempted disclosure, even when
    // the first fails. A second, different threshold violates both limits.
    fn emit(&mut self, output: &Output, errors: &mut Errors) {
        let declaration = self.declaration;
        let role = &declaration.name.value;
        let obs = output.observation;
        let ceiling = declaration.observe.value;
        let Emission {
            combined,
            permitted,
            over_quota,
        } = classify(
            self.disclosed,
            obs,
            ceiling,
            output.role,
            self.posts,
            declaration.quota.value,
        );
        let yard = output.role == Role::Yard;
        let message = if yard && obs == Observation::WithinRange(THRESHOLD) {
            Some(format!(
                "{obs:?} has the opposite polarity to the approved yard review {REVIEW:?}"
            ))
        } else if !permitted {
            let disclosure = match self.first {
                Some(first) if self.disclosed == InfoClass::of(first.observation) => {
                    format!("{:?} and {obs:?} join to {combined:?}", first.observation)
                }
                Some(_) => format!("{obs:?} brings the combined disclosure to {combined:?}"),
                None => format!("this output reveals {obs:?}"),
            };
            let limit = if yard && obs != REVIEW {
                REVIEW
            } else {
                ceiling
            };
            Some(format!(
                "{disclosure}, outside the {role} ceiling {limit:?}"
            ))
        } else {
            None
        };
        if let Some(message) = message {
            errors.report(Diagnostic::new(output.span, message).related(
                declaration.observe.span,
                format!("{role} declares {ceiling:?} here"),
            ));
        }
        self.disclosed = combined;
        if yard {
            self.posts += 1;
            let quota = declaration.quota.value.min(1);
            if over_quota {
                let unit = if self.posts == 1 { "post" } else { "posts" };
                let message = format!(
                    "yard outputs require {} {unit}, exceeding the quota of {quota}",
                    self.posts
                );
                let mut diagnostic = Diagnostic::new(output.span, message);
                if let Some(first) = self.first {
                    diagnostic = diagnostic.related(first.span, "first yard post reserved here");
                }
                errors
                    .report(diagnostic.related(declaration.quota.span, "yard quota declared here"));
            }
        }
        self.first.get_or_insert(*output);
    }
}

#[derive(Default)]
struct Roles<'a> {
    owner: Option<Recipient<'a>>,
    yard: Option<Recipient<'a>>,
}

impl<'a> Roles<'a> {
    fn declare(&mut self, d: &'a Declaration, errors: &mut Errors) {
        let name = &d.name.value;
        let (slot, max_quota) = match name.as_str() {
            "owner" => (&mut self.owner, 0),
            "yard" => {
                if d.observe.value != REVIEW {
                    errors.report(Diagnostic::new(
                        d.observe.span,
                        format!(
                            "yard requires exactly {REVIEW:?}, found {:?}",
                            d.observe.value
                        ),
                    ));
                }
                (&mut self.yard, 1)
            }
            _ => {
                errors.report(Diagnostic::new(
                    d.name.span,
                    format!("unknown domain '{name}', expected owner or yard"),
                ));
                return;
            }
        };
        if d.quota.value > max_quota {
            errors.report(Diagnostic::new(
                d.quota.span,
                format!("{name} quota cannot exceed {max_quota}"),
            ));
        }
        if let Some(prior) = slot {
            errors.report(
                Diagnostic::new(d.name.span, format!("duplicate domain '{name}'"))
                    .related(prior.declaration.name.span, "first declared here"),
            );
            return;
        }
        *slot = Some(Recipient {
            declaration: d,
            disclosed: InfoClass::Nothing,
            first: None,
            posts: 0,
        });
    }
}

#[derive(Clone, Copy)]
struct TypedNode {
    node: usize,
    obs: Observation,
    depth: usize,
}

enum Binding {
    Pending(Span),
    // A failed definition still reserves its name. Avoid cascades at uses.
    Defined(Span, Option<TypedNode>),
}

struct Graph<'a> {
    width: usize,
    fuel: Spanned<usize>,
    names: BTreeMap<&'a str, Binding>,
    nodes: Vec<LocatedNode>,
    outputs: Vec<Output>,
    cost: Cost,
    errors: Errors,
}

impl<'a> Graph<'a> {
    fn expression(&mut self, expr: &Expr) -> Option<TypedNode> {
        let span = expr.span;
        let (node, obs, depth) = match &expr.value {
            ExprKind::Name(name) => {
                let diagnostic = match self.names.get(name.as_str()) {
                    Some(Binding::Defined(_, value)) => return *value,
                    Some(Binding::Pending(definition)) => Diagnostic::new(
                        span,
                        format!("forward reference or cycle involving '{name}'"),
                    )
                    .related(*definition, "definition must be complete before use"),
                    None if name == "batch" => Diagnostic::new(
                        span,
                        "batch requires a Signalbook root such as Extrema(batch)",
                    ),
                    None => Diagnostic::new(span, format!("unknown name '{name}'")),
                };
                self.errors.report(diagnostic);
                return None;
            }
            ExprKind::Scan | ExprKind::Root(_) => {
                let (node, obs) = match expr.value {
                    ExprKind::Scan => (GraphNode::Scan, Observation::Extrema),
                    ExprKind::Root(obs @ Observation::OrderStatistic(k)) => {
                        (GraphNode::OrderStatistic(k), obs)
                    }
                    ExprKind::Root(obs @ Observation::CountAtLeast(k)) => {
                        (GraphNode::CountAtLeast(k), obs)
                    }
                    ExprKind::Root(Observation::SumClamped) => {
                        (GraphNode::SumClamped, Observation::SumClamped)
                    }
                    _ => return None,
                };
                let Some(cost) = crate::graph::root_cost(self.width, obs) else {
                    self.errors
                        .report(Diagnostic::new(span, "invalid rank or batch width"));
                    return None;
                };
                self.cost.work = self.cost.work.saturating_add(cost.work);
                if self.cost.work > self.fuel.value {
                    self.errors.report(
                        Diagnostic::new(
                            span,
                            format!(
                                "{obs:?} needs {} fuel ({} total), exceeding the grant of {}",
                                cost.work, self.cost.work, self.fuel.value
                            ),
                        )
                        .related(self.fuel.span, "fuel limit declared here"),
                    );
                }
                (node, obs, cost.depth)
            }
            ExprKind::Project(projection, parent) => {
                let source = self.expression(parent)?;
                return self.project(source, *projection, span, parent.span);
            }
            ExprKind::Refine(input, steps, parent) => {
                let mut source = self.expression(parent)?;
                if *input != source.obs {
                    self.errors.report(Diagnostic::new(
                        span,
                        format!("theory expects {input:?}, found {:?}", source.obs),
                    ));
                    return None;
                }
                for &op in steps {
                    source = self.project(source, op, span, parent.span)?;
                }
                return Some(source);
            }
        };
        self.push(node, obs, depth, span)
    }

    fn project(
        &mut self,
        source: TypedNode,
        projection: Projection,
        span: Span,
        parent: Span,
    ) -> Option<TypedNode> {
        let Some(obs) = projection.output(source.obs) else {
            self.errors.report(
                Diagnostic::new(span, format!("{projection:?} cannot read {:?}", source.obs))
                    .related(parent, format!("this expression yields {:?}", source.obs)),
            );
            return None;
        };
        self.push(
            GraphNode::Project {
                parent: source.node,
                projection,
            },
            obs,
            source.depth + 1,
            span,
        )
    }

    fn push(
        &mut self,
        node: GraphNode,
        obs: Observation,
        depth: usize,
        span: Span,
    ) -> Option<TypedNode> {
        if self.nodes.len() >= MAX_NODES {
            self.errors.report(Diagnostic::new(
                span,
                format!("graph exceeds {MAX_NODES} nodes"),
            ));
            return None;
        }
        self.cost.depth = self.cost.depth.max(depth);
        let index = self.nodes.len();
        self.nodes.push(LocatedNode { node, span });
        Some(TypedNode {
            node: index,
            obs,
            depth,
        })
    }

    fn define(&mut self, name: &'a Spanned<String>, expr: &Expr, roles: &Roles) {
        let key = name.value.as_str();
        if key == "batch"
            || key == "owner" && roles.owner.is_some()
            || key == "yard" && roles.yard.is_some()
        {
            self.errors
                .report(Diagnostic::new(name.span, format!("cannot shadow '{key}'")));
            return;
        }
        if let Some(Binding::Defined(previous, _)) = self.names.get(key) {
            self.errors.report(
                Diagnostic::new(name.span, format!("duplicate definition of '{key}'"))
                    .related(*previous, "first defined here"),
            );
            return;
        }
        let value = self.expression(expr);
        self.names.insert(key, Binding::Defined(name.span, value));
    }

    fn emit(&mut self, name: &Spanned<String>, values: &[Expr], roles: &mut Roles) {
        let target = match name.value.as_str() {
            "owner" => roles.owner.as_mut().map(|d| (Role::Owner, d)),
            "yard" => roles.yard.as_mut().map(|d| (Role::Yard, d)),
            _ => None,
        };
        let Some((role, recipient)) = target else {
            self.errors.report(Diagnostic::new(
                name.span,
                format!("undeclared domain '{}'", name.value),
            ));
            return;
        };
        for expr in values {
            if self.outputs.len() >= MAX_OUTPUTS {
                self.errors.report(Diagnostic::new(
                    expr.span,
                    format!("graph exceeds {MAX_OUTPUTS} outputs"),
                ));
                return;
            }
            if let Some(value) = self.expression(expr) {
                let output = Output {
                    role,
                    node: value.node,
                    observation: value.obs,
                    span: expr.span,
                };
                recipient.emit(&output, &mut self.errors);
                self.outputs.push(output);
            }
        }
    }
}

pub(super) fn check(source: Source) -> Result<CompiledService, Vec<Diagnostic>> {
    let mut errors = Errors::default();
    let width = source.width.value;
    if !(1..=MAX_WIDTH).contains(&width) {
        errors.report(Diagnostic::new(
            source.width.span,
            format!("batch width must be in 1..={MAX_WIDTH}"),
        ));
    }
    if source.mode.value != CostMode::Oblivious {
        errors.report(Diagnostic::new(
            source.mode.span,
            "private batches require cost oblivious",
        ));
    }
    if source.verify.value > MAX_VERIFY {
        errors.report(Diagnostic::new(
            source.verify.span,
            format!("verify limit cannot exceed {MAX_VERIFY}"),
        ));
    }
    let mut roles = Roles::default();
    for declaration in &source.domains {
        roles.declare(declaration, &mut errors);
    }
    if roles.owner.is_none() {
        errors.report(Diagnostic::new(
            source.name.span,
            "missing required domain owner",
        ));
    }

    // Predeclare only locations so a use-before-definition can point to both sites.
    let mut names = BTreeMap::new();
    for statement in &source.statements {
        if let Stmt::Let { name, .. } = statement {
            names
                .entry(name.value.as_str())
                .or_insert(Binding::Pending(name.span));
        }
    }
    let mut graph = Graph {
        width: if width <= MAX_WIDTH { width } else { 0 },
        fuel: source.fuel,
        names,
        nodes: Vec::new(),
        outputs: Vec::new(),
        cost: Cost { work: 0, depth: 0 },
        errors,
    };
    for statement in &source.statements {
        if graph.errors.0.len() == MAX_DIAGNOSTICS {
            break;
        }
        match statement {
            Stmt::Let { name, expr } => graph.define(name, expr, &roles),
            Stmt::Emit { domain, values } => graph.emit(domain, values, &mut roles),
        }
    }
    let Some(owner) = roles.owner.filter(|_| graph.errors.0.is_empty()) else {
        return Err(graph.errors.0);
    };
    Ok(CompiledService {
        name: source.name.value,
        width,
        fuel: source.fuel.value,
        owner: owner.domain(),
        yard: roles.yard.map(Recipient::domain),
        policy: GraphPolicy {
            objective: source.objective.value,
            max_verify: source.verify.value,
            ..GraphPolicy::default()
        },
        nodes: graph.nodes,
        outputs: graph.outputs,
        cost: graph.cost,
    })
}

#[cfg(kani)]
#[kani::proof]
fn frontend_yard_policy() {
    // For all thresholds, polarities and declared quotas, even if a
    // malformed grant bypassed the earlier quota check.
    let k: u16 = kani::any();
    let l: u16 = kani::any();
    let positive: bool = kani::any();
    let quota: usize = kani::any();
    let observation = if positive {
        Observation::SpreadFlag(k)
    } else {
        Observation::WithinRange(k)
    };
    let first = classify(
        InfoClass::Nothing,
        observation,
        REVIEW,
        Role::Yard,
        0,
        quota,
    );
    assert!(first.permitted == (positive && k == 10));
    assert!(first.over_quota == (quota == 0));
    let second = classify(
        first.combined,
        Observation::SpreadFlag(l),
        REVIEW,
        Role::Yard,
        1,
        quota,
    );
    assert!(second.over_quota);
    assert!((second.combined == InfoClass::Difference) == (k != l));
    assert!(second.permitted == (k == 10 && l == 10));
}

#[cfg(kani)]
#[kani::proof]
fn frontend_classify_any_observation() {
    use crate::contract::Scalar;
    let scalar = || match kani::any::<u8>() % 3 {
        0 => Scalar::Min,
        1 => Scalar::Max,
        _ => Scalar::Diff,
    };
    let observation = || {
        let a: u16 = kani::any();
        let b: u16 = kani::any();
        match kani::any::<u8>() % 13 {
            0 => Observation::Extrema,
            1 => Observation::Sorted,
            2 => Observation::OrderStatistic(a),
            3 => Observation::CountAtLeast(a),
            4 => Observation::SumClamped,
            5 => Observation::MinWeight,
            6 => Observation::MaxWeight,
            7 => Observation::Difference,
            8 => Observation::SpreadFlag(a),
            9 => Observation::WithinRange(a),
            10 => Observation::SpreadBucket(a),
            11 => Observation::SpreadBand {
                at_least: a,
                below: b,
            },
            _ => Observation::Pair(scalar(), scalar()),
        }
    };
    let prev = InfoClass::of(observation());
    let obs = observation();
    let ceiling = observation();
    let role = if kani::any() { Role::Owner } else { Role::Yard };
    let posts: usize = kani::any();
    let quota: usize = kani::any();
    let out = classify(prev, obs, ceiling, role, posts, quota);
    assert!(prev.is_within(out.combined));
    assert!(InfoClass::of(obs).is_within(out.combined));
    if out.permitted {
        assert!(out.combined.is_within(InfoClass::of(ceiling)));
        if role == Role::Yard {
            assert!(obs == REVIEW);
        }
    }
    if role == Role::Yard && posts >= 1 {
        assert!(out.over_quota);
    }
    if role == Role::Owner {
        assert!(!out.over_quota);
    }
}

#[cfg(test)]
mod tests {
    use super::super::parser::parse;
    use super::*;
    use crate::contract::Projection::*;
    use crate::evolution::CostImprovement;
    use GraphNode::{Project, Scan};

    const FARM: &str = include_str!("../../examples/farm.pasco");
    const YARD: &str = "SpreadFlag(gap, 10)";

    fn errors(text: &str) -> Vec<Diagnostic> {
        check(parse(text).unwrap()).expect_err("invalid service")
    }

    fn graph(body: &str) -> String {
        let (grant, _) = FARM.split_once("graph {").unwrap();
        let (_, policy) = FARM.split_once("evolve {").unwrap();
        format!("{grant}graph {{ {body} }} evolve {{{policy}")
    }

    #[test]
    fn farm_keeps_source_order_and_shares_the_difference() {
        let service = check(parse(FARM).unwrap()).unwrap();
        let project = |parent, projection| Project { parent, projection };
        let band = And {
            at_least: 10,
            below: 20,
        };
        let nodes: Vec<_> = service.nodes.into_iter().map(|n| n.node).collect();
        assert_eq!(
            nodes,
            [
                Scan,
                project(0, Diff),
                project(0, Min),
                project(0, Max),
                project(1, band),
                project(1, Threshold(10))
            ]
        );
        let ids: Vec<_> = service.outputs.iter().map(|o| o.node).collect();
        assert_eq!(ids, [2, 3, 1, 4, 5]);
        assert_eq!((service.cost.work, service.cost.depth), (46, 17));
        assert_eq!(service.policy, GraphPolicy::default());
    }

    #[test]
    fn fuel_and_review_errors_link_expressions_to_their_grants() {
        let text = FARM.replace("46", "45");
        let errs = errors(&text);
        let fuel = &errs[0];
        assert!(fuel.message.contains("46 fuel"));
        assert_eq!(&text[fuel.span.start..fuel.span.end], "Extrema(batch)");
        let limit = fuel.related[0].0;
        assert_eq!(&text[limit.start..limit.end], "45");

        let extra = format!("{YARD}, SpreadFlag(gap, 20)");
        let text = FARM.replace(YARD, &extra);
        let errs = errors(&text);
        assert_eq!(errs.len(), 2);
        assert!(
            errs[0]
                .message
                .contains("SpreadFlag(10) and SpreadFlag(20) join to Difference")
        );
        assert!(errs[1].message.contains("quota of 1"));
        for err in errs {
            assert_eq!(&text[err.span.start..err.span.end], "SpreadFlag(gap, 20)");
            assert!(!err.related.is_empty());
        }
        let repeated = errors(&FARM.replace(YARD, &format!("{YARD}, {YARD}")));
        assert_eq!(repeated.len(), 1);
        assert!(repeated[0].message.contains("quota"));
        let inverted = errors(&FARM.replace(YARD, "WithinRange(gap, 10)"));
        assert!(inverted[0].message.contains("opposite polarity"));
    }

    #[test]
    fn a_source_cannot_raise_yard_limits_or_broaden_owner_views() {
        let bad = FARM
            .replace("oblivious", "adaptive")
            .replace("SpreadFlag(10); quota 1", "Difference; quota 2")
            .replace(YARD, &format!("{YARD}, SpreadFlag(gap, 20)"));
        let messages = errors(&bad);
        for reason in [
            "oblivious",
            "exactly SpreadFlag(10)",
            "quota cannot exceed 1",
            "join to Difference",
            "quota of 1",
        ] {
            assert!(
                messages.iter().any(|d| d.message.contains(reason)),
                "{reason}"
            );
        }
        let restricted = graph("r = Extrema(batch) emit owner <- Min(r), Max(r)")
            .replace("observe Extrema", "observe MinWeight");
        assert!(errors(&restricted)[0].message.contains("join to Extrema"));
    }

    #[test]
    fn roles_are_declared_once_and_do_not_confer_ambient_authority() {
        let owner = "domain owner { observe Extrema; quota 0 }";
        let yard = "domain yard  { observe SpreadFlag(10); quota 1 }";
        for (from, to, reason) in [
            (owner, "", "missing required domain owner"),
            (yard, owner, "duplicate domain"),
            (yard, "", "undeclared domain"),
            ("domain yard", "domain gate", "unknown domain"),
            ("quota 0", "quota 1", "owner quota"),
            ("quota 1", "quota 0", "quota of 0"),
            (
                "SpreadFlag(10)",
                "WithinRange(10)",
                "exactly SpreadFlag(10)",
            ),
        ] {
            let rejected = errors(&FARM.replace(from, to));
            assert!(
                rejected.iter().any(|d| d.message.contains(reason)),
                "{reason}"
            );
        }
    }

    #[test]
    fn aliases_do_not_cost_nodes_and_nested_projections_keep_their_observations() {
        let text = graph("r = Extrema(batch) x = r emit owner <- x, WithinRange(Diff(x), 12), r")
            .replace("domain yard  { observe SpreadFlag(10); quota 1 }", "")
            .replace("pareto(work, depth)", "work")
            .replace("2000", "123");
        let service = check(parse(&text).unwrap()).unwrap();
        assert!(service.yard.is_none());
        assert_eq!(service.nodes.len(), 4);
        assert_eq!(service.outputs[0].node, service.outputs[2].node);
        assert_eq!(service.outputs[1].observation, Observation::WithinRange(12));
        assert_eq!(service.policy.objective, CostImprovement::Work);
        assert_eq!(service.policy.max_verify, 123);
    }

    #[test]
    fn bad_references_and_parents_are_rejected_at_the_use_site() {
        for (body, reason) in [
            ("x = misspelled", "unknown name"),
            ("a = b b = Extrema(batch)", "forward reference"),
            ("a = b b = a", "cycle"),
            ("a = Extrema(batch) a = a", "duplicate definition"),
            ("batch = Extrema(batch)", "shadow"),
            ("yard = Extrema(batch)", "shadow"),
            ("emit owner <- batch", "Extrema(batch)"),
            (
                "emit owner <- Min(Diff(Extrema(batch)))",
                "cannot read Difference",
            ),
            ("emit guest <- Extrema(batch)", "undeclared domain"),
            ("r = Extrema(batch) unused = Extrema(batch)", "92 total"),
        ] {
            assert!(errors(&graph(body))[0].message.contains(reason), "{body}");
        }
    }

    #[test]
    fn width_node_slot_and_error_bounds_are_independent() {
        for width in [0, MAX_WIDTH + 1, usize::MAX] {
            let bad = FARM.replace("<16>", &format!("<{width}>"));
            assert!(errors(&bad)[0].message.contains("width"));
        }
        for (expr, max, noun) in [
            ("Identity(r)", MAX_NODES - 1, "nodes"),
            ("r", MAX_OUTPUTS, "outputs"),
        ] {
            let body = |n| {
                graph(&format!(
                    "r = Extrema(batch) emit owner <- {}",
                    vec![expr; n].join(", ")
                ))
            };
            assert!(check(parse(&body(max)).unwrap()).is_ok());
            assert!(errors(&body(max + 1))[0].message.contains(noun));
        }
        assert_eq!(
            errors(&graph(&"emit owner <- missing ".repeat(100))).len(),
            MAX_DIAGNOSTICS
        );
    }
}
