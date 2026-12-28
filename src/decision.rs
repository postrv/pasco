//! Total, bounded decisions. An owner controls all grants and ordered outputs.
//! A replacement can supply expressions only. Its evidence is re-derived.
pub mod cases;
mod checker;
mod expr;
pub mod history;
pub use history::DecisionHistory;
#[cfg(kani)]
mod kani;
mod parser;
pub mod plan;
pub mod runtime;
pub use runtime::*;
pub mod temporal;
pub mod theories;

use crate::diff::Report;
use crate::digest::{Digest, sha256};
use crate::evolution::{Cost, CostImprovement};
use checker::Verdict;
use expr::*;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Scalar {
    U16,
    U32,
    U64,
}
impl Scalar {
    fn parse(s: &str) -> Option<Self> {
        match s {
            "u16" => Some(Self::U16),
            "u32" => Some(Self::U32),
            "u64" => Some(Self::U64),
            _ => None,
        }
    }
    pub fn bits(self) -> u8 {
        match self {
            Self::U16 => 16,
            Self::U32 => 32,
            Self::U64 => 64,
        }
    }
    pub fn max(self) -> u64 {
        u64::MAX >> (64 - self.bits())
    }
}

/// Window policy parameters use the collector's public offsets and ticks.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct WindowPolicy {
    pub disjoint: bool,
    pub cadence: Option<u64>,
    pub budget: Option<u64>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Domain {
    name: String,
    quota: usize,
    views: Vec<Expr>,
}
#[derive(Clone, Debug)]
struct Slot {
    name: String,
    domain: usize,
    law: Expr,
    expr: Expr,
}

/// Immutable, validated decision. Only admission can construct a replacement.
/// The private expressions are never deserialized as trusted data.
#[derive(Clone, Debug)]
pub struct Decision {
    name: String,
    width: usize,
    scalar: Scalar,
    unit: String,
    fuel: usize,
    verify: usize,
    objective: CostImprovement,
    window: WindowPolicy,
    domains: Vec<Domain>,
    slots: Vec<Slot>,
    names: BTreeMap<String, Expr>,
    theories: BTreeMap<String, Expr>,
}

impl Decision {
    pub fn name(&self) -> &str {
        &self.name
    }
    pub fn width(&self) -> usize {
        self.width
    }
    pub fn scalar(&self) -> Scalar {
        self.scalar
    }
    pub fn unit(&self) -> &str {
        &self.unit
    }
    pub fn window_policy(&self) -> WindowPolicy {
        self.window
    }
    pub fn fuel_limit(&self) -> usize {
        self.fuel
    }
    pub fn verify_limit(&self) -> usize {
        self.verify
    }
    pub fn objective(&self) -> CostImprovement {
        self.objective
    }
    pub fn outputs(&self) -> impl Iterator<Item = (&str, &str)> {
        self.slots.iter().filter_map(|s| {
            self.domains
                .get(s.domain)
                .map(|d| (d.name.as_str(), s.name.as_str()))
        })
    }
    pub fn cost(&self) -> Cost {
        self.slots.iter().map(|s| s.expr.cost(self.width)).fold(
            Cost { work: 0, depth: 0 },
            |a, b| Cost {
                work: a.work + b.work,
                depth: a.depth.max(b.depth),
            },
        )
    }
    fn parse(text: &str) -> Verdict<Self> {
        let owner = parser::law(text).map_err(|e| Box::new(Report::invalid(e)))?;
        theories::prove(&owner)?;
        Ok(owner)
    }
    fn checked(text: &str) -> Verdict<Self> {
        let law = Self::parse(text)?;
        law.check_bounds()?;
        checker::validate(&law)?;
        Ok(law)
    }
    fn check_bounds(&self) -> Verdict<()> {
        for (i, d) in self.domains.iter().enumerate() {
            let emitted = self.slots.iter().filter(|s| s.domain == i).count();
            if d.name != "owner" && emitted > d.quota || d.name == "owner" && d.quota != 0 {
                return Err(Box::new(Report::new(
                    3,
                    format!(
                        "Domain {} exceeds its post quota or grants external posts to owner.",
                        d.name
                    ),
                )));
            }
        }
        if self.cost().work > self.fuel {
            return Err(Box::new(Report::new(
                3,
                "Execution exceeds the fuel ceiling.",
            )));
        }
        Ok(())
    }
    /// Validate the entire source, including
    /// any temporal contract, then extract its exact-output sensor. A sensor
    /// approval alone never approves the surrounding monitor or a strategy.
    pub fn compile_sensor(text: &str) -> Result<(Self, Option<Digest>), String> {
        Self::checked_sensor(text)
            .map(|(sensor, monitor)| (sensor, monitor.map(|(_, id)| id)))
            .map_err(|e| e.message)
    }

    fn checked_sensor(text: &str) -> Verdict<(Self, Option<(temporal::Spec, Digest)>)> {
        let invalid = |msg| Box::new(Report::invalid(msg));
        let (sensor, spec) = parser::sensor(text).map_err(invalid)?;
        theories::prove(&sensor)?;
        sensor.check_bounds()?;
        checker::validate(&sensor)?;
        let monitor = spec
            .map(|spec| temporal::bind(&sensor, &spec).map(|id| (spec, id)))
            .transpose()
            .map_err(invalid)?;
        Ok((sensor, monitor))
    }

    /// Validate the owner source, including the combined disclosure of every domain.
    pub fn compile(text: &str) -> Result<Self, String> {
        Self::checked(text).map_err(|e| e.message)
    }

    fn candidate(&self, source: &str) -> Verdict<(Self, Report, Vec<u8>)> {
        let next =
            parser::implementation(self, source).map_err(|e| Box::new(Report::invalid(e)))?;
        next.check_bounds()?;
        let (r, bytes) = checker::prove(self, &next)?;
        Ok((next, r, bytes))
    }
    /// Admit equivalent expressions within the grant. Strict improvement is
    /// a separate requirement for automatic upgrades in a revision history.
    pub fn with_impl(&self, source: &str) -> Verdict<Self> {
        self.candidate(source).map(|(next, _, _)| next)
    }

    /// Reconstruct the normalized decision certificate for independent replay.
    pub fn certificate(&self) -> Verdict<Vec<u8>> {
        checker::prove(self, self).map(|(_, bytes)| bytes)
    }

    /// Owner diagnostics only. External release must go through a host permit.
    pub fn evaluate(&self, input: &[u64], fuel: &mut crate::Fuel) -> Result<Vec<bool>, String> {
        if input.len() != self.width {
            return Err(format!("expected {} readings", self.width));
        }
        fuel.reserve(self.cost().work)
            .map_err(|_| "insufficient fuel")?;
        if input.iter().fold(0, |acc, x| acc | *x) > self.scalar.max() {
            return Err("reading outside scalar range".into());
        }
        Ok(self.slots.iter().map(|s| s.expr.eval(input)).collect())
    }

    /// Versioned owner identity. Bind all named laws and theory implementations,
    /// even unused ones, along with units, ordered bindings and grants.
    /// Exclude proposed output replacements and live sink IDs.
    pub fn contract_id(&self) -> Digest {
        sha256(&self.owner_bytes())
    }

    /// Canonical typed contract for independent owner approval. This is the
    /// complete preimage of [`Self::contract_id`], including named rules.
    pub fn owner_bytes(&self) -> Vec<u8> {
        // Keep existing pins for services without theories. A v1 history
        // never committed to the implementation selected by a theory name.
        let mut out = if self.theories.is_empty() {
            b"Pasco decision contract v1\0".to_vec()
        } else {
            b"Pasco decision contract v2\0".to_vec()
        };
        string(&mut out, &self.name);
        string(&mut out, &self.unit);
        out.push(self.scalar.bits());
        out.extend((self.width as u16).to_le_bytes());
        out.extend((self.fuel as u64).to_le_bytes());
        out.extend((self.verify as u64).to_le_bytes());
        out.push(match self.objective {
            CostImprovement::Work => 1,
            CostImprovement::Depth => 2,
            CostImprovement::Pareto => 3,
        });
        out.push(u8::from(self.window.disjoint));
        out.extend(self.window.cadence.unwrap_or(0).to_le_bytes());
        out.extend(self.window.budget.unwrap_or(0).to_le_bytes());
        encode_names(&mut out, &self.names);
        if !self.theories.is_empty() {
            encode_names(&mut out, &self.theories);
        }
        out.push(self.domains.len() as u8);
        for d in &self.domains {
            string(&mut out, &d.name);
            out.push(d.quota as u8);
            out.push(d.views.len() as u8);
            for e in &d.views {
                encode(&mut out, e);
            }
        }
        out.push(self.slots.len() as u8);
        for s in &self.slots {
            string(&mut out, &s.name);
            out.push(s.domain as u8);
            encode(&mut out, &s.law);
        }
        out
    }

    /// Physical computation identity, scoped to the scalar type and width.
    pub fn impl_id(&self) -> Digest {
        sha256(&self.implementation_bytes())
    }

    fn implementation_bytes(&self) -> Vec<u8> {
        let mut out = plan::IMPLEMENTATION.to_vec();
        out.push(self.scalar.bits());
        out.extend((self.width as u16).to_le_bytes());
        out.push(self.slots.len() as u8);
        for s in &self.slots {
            encode(&mut out, &s.expr);
        }
        out
    }
}

fn string(out: &mut Vec<u8>, s: &str) {
    out.extend((s.len() as u16).to_le_bytes());
    out.extend(s.as_bytes());
}

fn encode_names(out: &mut Vec<u8>, names: &BTreeMap<String, Expr>) {
    out.push(names.len() as u8);
    for (name, expr) in names {
        string(out, name);
        encode(out, expr);
    }
}

fn encode(out: &mut Vec<u8>, expr: &Expr) {
    out.extend((expr.ops.len() as u16).to_le_bytes());
    for op in &expr.ops {
        match *op {
            Op::Const(b) => out.push(u8::from(b)),
            Op::Not => out.push(2),
            Op::And => out.push(3),
            Op::Or => out.push(4),
            Op::Test(q, cmp, k) => {
                match q {
                    Query::Rank(i) => {
                        out.push(5);
                        out.extend(i.to_le_bytes());
                    }
                    Query::Min => out.push(6),
                    Query::Max => out.push(7),
                    Query::Count(t) => {
                        out.push(8);
                        out.extend(t.to_le_bytes());
                    }
                    Query::Below(t) => {
                        out.push(9);
                        out.extend(t.to_le_bytes());
                    }
                }
                out.push(match cmp {
                    Cmp::Ge => 0,
                    Cmp::Gt => 1,
                    Cmp::Lt => 2,
                    Cmp::Le => 3,
                });
                out.extend(k.to_le_bytes());
            }
        }
    }
}

/// Recognize the decision header without mistaking comments for declarations.
pub fn is_decision(source: &str) -> bool {
    parser::is_decision(source)
}

/// Compare the sensor only. No controller or effect is admitted here.
pub fn review(law: &str, implementation: &str) -> Report {
    review_sensor(law, implementation).report
}

/// The checked owner identity binds a split review to the sensor and its
/// surrounding monitor. Only the sensor's implementation is being compared.
pub struct SensorReview {
    pub report: Report,
    pub contract_id: Option<Digest>,
    pub monitor_id: Option<Digest>,
    pub recipients: Vec<String>,
}

impl SensorReview {
    pub fn json(&self) -> String {
        use crate::diff::quote;
        let id = |digest: Option<Digest>| {
            digest.map_or_else(|| "null".to_string(), |d| quote(&d.to_string()))
        };
        let recipients = self
            .recipients
            .iter()
            .map(|d| quote(d))
            .collect::<Vec<_>>()
            .join(",");
        self.report.json_with_fields(&format!(
            r#","scope":"sensor","contract_id":{},"monitor_id":{},"recipients":[{}]"#,
            id(self.contract_id),
            id(self.monitor_id),
            recipients
        ))
    }
}

pub fn review_sensor(law: &str, implementation: &str) -> SensorReview {
    let (sensor, monitor) = match Decision::checked_sensor(law) {
        Ok(pair) => pair,
        Err(report) => {
            return SensorReview {
                report: *report,
                contract_id: None,
                monitor_id: None,
                recipients: Vec::new(),
            };
        }
    };
    SensorReview {
        report: match sensor.candidate(implementation) {
            Ok((_, report, _)) => report,
            Err(report) => *report,
        },
        contract_id: Some(sensor.contract_id()),
        monitor_id: monitor.map(|(_, id)| id),
        recipients: sensor
            .outputs()
            .map(|(domain, _)| domain.to_owned())
            .collect(),
    }
}

/// Compare two complete decision services. Policy changes take precedence
/// over a functional mismatch. Preserve paired witnesses for a new leak.
pub fn compare(base: &str, candidate: &str) -> Report {
    let a = match Decision::checked(base) {
        Ok(x) => x,
        Err(e) => return *e,
    };
    let b = match Decision::parse(candidate) {
        Ok(x) => x,
        Err(e) => return *e,
    };
    let mut changes = Vec::new();
    for (changed, name) in [
        (a.name != b.name, "service"),
        (
            a.width != b.width || a.unit != b.unit || a.scalar != b.scalar,
            "input",
        ),
        (a.fuel != b.fuel, "fuel"),
        (a.window != b.window, "window"),
        (a.objective != b.objective, "objective"),
        (a.verify != b.verify, "verify"),
        (
            a.names != b.names || a.theories != b.theories,
            "theories or helper laws",
        ),
        (a.domains != b.domains, "recipient, disclosure or quota"),
        (a.outputs().ne(b.outputs()), "ordered bindings"),
    ] {
        if changed {
            changes.push(name.to_owned());
        }
    }
    if !changes.is_empty() {
        let mut r = Report::new(3, "The owner must review changed policy or bindings.");
        r.before = Some(a.cost());
        r.after = Some(b.cost());
        r.policy_changes = changes;
        if a.width == b.width && a.scalar == b.scalar && a.unit == b.unit {
            let mut probe = b.clone();
            probe.verify = probe.verify.min(a.verify);
            for d in &mut probe.domains {
                if let Some(prior) = a.domains.iter().find(|p| p.name == d.name) {
                    d.views.clone_from(&prior.views);
                }
            }
            if probe.domains.iter().map(|d| d.views.len()).sum::<usize>() <= 64
                && let Err(e) = checker::validate(&probe)
            {
                r.witness = e.witness;
                r.second_witness = e.second_witness;
                r.witness_suffix = e.witness_suffix;
                r.slot = e.slot;
                r.verify_used = e.verify_used;
            }
        }
        return r;
    }
    match b.check_bounds().and_then(|()| checker::prove(&a, &b)) {
        Ok((report, _)) => report,
        Err(e) => *e,
    }
}
