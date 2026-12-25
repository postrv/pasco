//! Bounded, source-spanned syntax for private farm services.

use super::SelectionKind;
use crate::contract::{CostMode, Observation, Projection, Scalar};
use crate::evolution::CostImprovement;
use std::collections::BTreeMap;

mod refinements;

pub const MAX_SOURCE: usize = 64 * 1024;
const MAX_TOKENS: usize = 4096;
const MAX_DEPTH: usize = 32;

/// Half-open UTF-8 byte offsets in the source file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: Span,
    pub message: String,
    pub related: Vec<(Span, String)>,
}

impl Diagnostic {
    pub fn new(span: Span, message: impl Into<String>) -> Self {
        Self {
            span,
            message: message.into(),
            related: Vec::new(),
        }
    }

    pub fn related(mut self, span: Span, message: impl Into<String>) -> Self {
        self.related.push((span, message.into()));
        self
    }

    pub fn render(&self, file: &str, source: &str) -> String {
        // Oversized input can itself be the error. Bound the excerpt too.
        let source = source
            .get(..source.floor_char_boundary(MAX_SOURCE))
            .unwrap_or_default();
        let label = |span: Span, kind: &str, message: &str| {
            let start = source.floor_char_boundary(span.start.min(source.len()));
            let (prefix, suffix) = source.split_at_checked(start).unwrap_or_default();
            let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
            let left = prefix.rsplit('\n').next().unwrap_or_default();
            let right = suffix.split(['\n', '\r']).next().unwrap_or_default();
            let col = left.chars().count() + 1;
            let pad: String = left
                .chars()
                .map(|c| if c == '\t' { c } else { ' ' })
                .collect();
            let width = span.end.saturating_sub(start).min(right.len());
            let marks = "^".repeat(
                right
                    .get(..right.floor_char_boundary(width))
                    .unwrap_or_default()
                    .chars()
                    .count()
                    .max(1),
            );
            format!("{file}:{line}:{col}: {kind}: {message}\n  {left}{right}\n  {pad}{marks}")
        };
        let mut output = label(self.span, "error", &self.message);
        for (span, message) in &self.related {
            output.push('\n');
            output.push_str(&label(*span, "note", message));
        }
        output
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Spanned<T> {
    pub value: T,
    pub span: Span,
}

impl<T> Spanned<T> {
    fn with<U>(self, value: U) -> Spanned<U> {
        Spanned {
            value,
            span: self.span,
        }
    }
}

#[derive(Debug)]
pub(super) struct Source {
    pub selection: Option<SelectionKind>,
    pub name: Spanned<String>,
    pub width: Spanned<usize>,
    pub fuel: Spanned<usize>,
    pub mode: Spanned<CostMode>,
    pub domains: Vec<Domain>,
    pub statements: Vec<Stmt>,
    pub objective: Spanned<CostImprovement>,
    pub verify: Spanned<usize>,
}

#[derive(Debug)]
pub(super) struct Domain {
    pub name: Spanned<String>,
    pub observe: Spanned<Observation>,
    pub quota: Spanned<usize>,
}

#[derive(Debug)]
pub(super) enum Stmt {
    Let {
        name: Spanned<String>,
        expr: Expr,
    },
    Emit {
        domain: Spanned<String>,
        values: Vec<Expr>,
    },
}

pub(super) type Expr = Spanned<ExprKind>;

#[derive(Debug)]
pub(super) enum ExprKind {
    Name(String),
    Scan,
    Root(Observation),
    Refine(Observation, Vec<Projection>, Box<Expr>),
    Project(Projection, Box<Expr>),
}

type Token<'a> = Spanned<&'a str>;
type Parsed<T> = Result<T, Diagnostic>;

fn lex(source: &str) -> Parsed<Vec<Token<'_>>> {
    if source.len() > MAX_SOURCE {
        let start = source.floor_char_boundary(MAX_SOURCE);
        return Err(Diagnostic::new(
            Span { start, end: start },
            "source exceeds 64 KiB",
        ));
    }
    let mut tokens = Vec::new();
    let mut rest = source.trim_ascii_start();
    while let Some(c) = rest.chars().next() {
        if rest.starts_with("//") || c == '#' {
            rest = rest
                .split_once('\n')
                .map_or("", |(_, tail)| tail.trim_ascii_start());
            continue;
        }
        let start = source.len() - rest.len();
        let at = Span {
            start,
            end: start + c.len_utf8(),
        };
        if tokens.len() == MAX_TOKENS {
            return Err(Diagnostic::new(
                at,
                format!("source exceeds {MAX_TOKENS} tokens"),
            ));
        }
        let len = if c.is_ascii_alphanumeric() || c == '_' {
            rest.find(|x: char| !x.is_ascii_alphanumeric() && x != '_')
                .unwrap_or(rest.len())
        } else if rest.starts_with("<=") || rest.starts_with("<-") || rest.starts_with("..") {
            2
        } else if "<>{}(),;=".contains(c) {
            1
        } else {
            return Err(Diagnostic::new(at, "unexpected character"));
        };
        let (value, tail) = rest
            .split_at_checked(len)
            .ok_or_else(|| Diagnostic::new(at, "invalid token"))?;
        tokens.push(Token {
            value,
            span: Span {
                start,
                end: start + len,
            },
        });
        rest = tail.trim_ascii_start();
    }
    Ok(tokens)
}

struct Parser<'a> {
    theories: BTreeMap<String, (Observation, Vec<Projection>)>,
    width: usize,
    tokens: std::vec::IntoIter<Token<'a>>,
    eof: Token<'a>,
}

pub(super) fn parse(source: &str) -> Parsed<Source> {
    let end = source.len();
    Parser {
        width: 0,
        theories: BTreeMap::new(),
        tokens: lex(source)?.into_iter(),
        eof: Token {
            value: "",
            span: Span { start: end, end },
        },
    }
    .service()
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Token<'a> {
        self.tokens.as_slice().first().copied().unwrap_or(self.eof)
    }

    fn next(&mut self) -> Token<'a> {
        self.tokens.next().unwrap_or(self.eof)
    }

    fn eat(&mut self, text: &str) -> bool {
        if self.peek().value == text {
            self.next();
            return true;
        }
        false
    }

    fn require(&mut self, text: &str) -> Parsed<Span> {
        let t = self.next();
        if t.value != text {
            return Err(Diagnostic::new(t.span, format!("expected `{text}`")));
        }
        Ok(t.span)
    }

    fn identifier(&mut self) -> Parsed<Token<'a>> {
        let t = self.next();
        if t.value
            .starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
        {
            Ok(t)
        } else {
            Err(Diagnostic::new(t.span, "expected an identifier"))
        }
    }

    fn name(&mut self) -> Parsed<Spanned<String>> {
        let t = self.identifier()?;
        Ok(t.with(t.value.to_owned()))
    }

    fn number(&mut self) -> Parsed<Spanned<usize>> {
        let t = self.next();
        let n = t.value.parse().map_err(|_| {
            Diagnostic::new(t.span, format!("expected an integer in 0..={}", usize::MAX))
        })?;
        Ok(t.with(n))
    }

    fn weight(&mut self) -> Parsed<Spanned<u16>> {
        let t = self.next();
        let n = t
            .value
            .parse()
            .map_err(|_| Diagnostic::new(t.span, "expected an integer in 0..=65535"))?;
        Ok(t.with(n))
    }

    fn service(&mut self) -> Parsed<Source> {
        while self.eat("theory") {
            self.theory()?;
            self.eat(";");
        }
        self.require("service")?;
        let name = self.name()?;
        self.require("<")?;
        let tagged = self.eat("Flock");
        if tagged {
            self.require("<")?;
        }
        let width = self.number()?;
        self.width = width.value;
        if tagged {
            self.require(">")?;
        }
        self.require(">")?;
        self.require("{")?;

        self.require("grant")?;
        self.require("{")?;
        self.require("fuel")?;
        self.require("<=")?;
        let fuel = self.number()?;
        self.eat(";");
        self.require("cost")?;
        let t = self.next();
        let mode = t.with(match t.value {
            "oblivious" => CostMode::Oblivious,
            "adaptive" => CostMode::Adaptive,
            _ => {
                return Err(Diagnostic::new(
                    t.span,
                    "expected `oblivious` or `adaptive`",
                ));
            }
        });
        self.eat(";");
        let mut domains = Vec::new();
        let mut statements = Vec::new();
        let selection = if tagged {
            Some(self.selection()?)
        } else {
            while self.eat("domain") {
                domains.push(self.domain()?);
                self.eat(";");
            }
            self.require("}")?;
            self.require("graph")?;
            self.require("{")?;
            while !self.eat("}") {
                statements.push(self.statement()?);
                self.eat(";");
            }
            None
        };

        self.require("evolve")?;
        self.require("{")?;
        self.require("preserves")?;
        self.require("exact_output")?;
        self.eat(";");
        self.require("improves")?;
        let t = self.next();
        let objective = match t.value {
            "work" => t.with(CostImprovement::Work),
            "depth" => t.with(CostImprovement::Depth),
            "pareto" => {
                self.require("(")?;
                self.require("work")?;
                self.require(",")?;
                self.require("depth")?;
                let end = self.require(")")?.end;
                Spanned {
                    value: CostImprovement::Pareto,
                    span: Span {
                        start: t.span.start,
                        end,
                    },
                }
            }
            _ => {
                return Err(Diagnostic::new(
                    t.span,
                    "expected `work`, `depth` or `pareto(work, depth)`",
                ));
            }
        };
        self.eat(";");
        self.require("verify")?;
        self.require("<=")?;
        let verify = self.number()?;
        self.eat(";");
        self.require("}")?;
        self.require("}")?;
        if let Some(extra) = self.tokens.next() {
            return Err(Diagnostic::new(
                extra.span,
                "unexpected input after service",
            ));
        }
        Ok(Source {
            selection,
            name,
            width,
            fuel,
            mode,
            domains,
            statements,
            objective,
            verify,
        })
    }

    // Flocks expose one exact tagged result to the owner only. No yard
    // capability can be constructed from this grammar.
    fn selection(&mut self) -> Parsed<SelectionKind> {
        self.require("domain")?;
        self.require("owner")?;
        self.require("{")?;
        self.require("observe")?;
        let t = self.next();
        let kind = match t.value {
            "MinSheepCanonical" => SelectionKind::Canonical,
            "MinSheepIndependent" => SelectionKind::Independent,
            _ => {
                return Err(Diagnostic::new(
                    t.span,
                    "expected a tagged minimum observation",
                ));
            }
        };
        self.eat(";");
        self.require("quota")?;
        self.require("0")?;
        self.eat(";");
        self.require("}")?;
        self.eat(";");
        self.require("}")?;
        self.require("graph")?;
        self.require("{")?;
        self.require("emit")?;
        self.require("owner")?;
        self.require("<-")?;
        self.require(t.value)?;
        self.require("(")?;
        self.require("batch")?;
        self.require(")")?;
        self.eat(";");
        self.require("}")?;
        Ok(kind)
    }

    fn observation(&mut self) -> Parsed<Spanned<Observation>> {
        use Observation::*;
        let t = self.next();
        let mut span = t.span;
        let value = match t.value {
            "Extrema" => Extrema,
            "MinWeight" => MinWeight,
            "MaxWeight" => MaxWeight,
            "Difference" => Difference,
            "Sorted" => Sorted,
            "SumClamped" => SumClamped,
            "OrderStatistic" | "CountAtLeast" => {
                self.require("(")?;
                let k = self.weight()?.value;
                span.end = self.require(")")?.end;
                if t.value == "OrderStatistic" {
                    OrderStatistic(k)
                } else {
                    CountAtLeast(k)
                }
            }
            "SpreadFlag" | "WithinRange" => {
                self.require("(")?;
                let k = self.weight()?.value;
                span.end = self.require(")")?.end;
                if t.value == "SpreadFlag" {
                    SpreadFlag(k)
                } else {
                    WithinRange(k)
                }
            }
            _ => return Err(Diagnostic::new(t.span, "unknown disclosure observation")),
        };
        Ok(Spanned { span, value })
    }

    fn domain(&mut self) -> Parsed<Domain> {
        let name = self.name()?;
        self.require("{")?;
        self.require("observe")?;
        let observe = self.observation()?;
        if let Observation::OrderStatistic(rank) = observe.value
            && usize::from(rank) >= self.width
        {
            return Err(Diagnostic::new(
                observe.span,
                "rank must be below the batch width",
            ));
        }
        self.eat(";");
        self.require("quota")?;
        let quota = self.number()?;
        self.eat(";");
        self.require("}")?;
        Ok(Domain {
            name,
            observe,
            quota,
        })
    }

    fn statement(&mut self) -> Parsed<Stmt> {
        if self.eat("emit") {
            let domain = self.name()?;
            self.require("<-")?;
            let mut values = Vec::new();
            loop {
                let t = self.peek();
                if matches!(t.value, "Sorted" | "TopK") {
                    self.next();
                    self.require("(")?;
                    self.require("batch")?;
                    let top = t.value == "TopK";
                    let n = if top {
                        self.require(",")?;
                        self.number()?.value
                    } else {
                        self.width
                    };
                    let span = Span {
                        start: t.span.start,
                        end: self.require(")")?.end,
                    };
                    if !(1..=crate::proof::MAX_WIDTH).contains(&self.width)
                        || !(1..=self.width).contains(&n)
                        || n > crate::graph::MAX_OUTPUTS
                    {
                        return Err(Diagnostic::new(
                            span,
                            "expected 1 to 64 ordered outputs within the batch width",
                        ));
                    }
                    for i in 0..n {
                        let rank = u16::try_from(if top { self.width - 1 - i } else { i })
                            .map_err(|_| {
                                Diagnostic::new(span, "rank must be below the batch width")
                            })?;
                        values.push(Spanned {
                            span,
                            value: ExprKind::Root(Observation::OrderStatistic(rank)),
                        });
                    }
                } else {
                    values.push(self.expr(0)?);
                }
                if !self.eat(",") {
                    break;
                }
            }
            Ok(Stmt::Emit { domain, values })
        } else {
            let name = self.name()?;
            self.require("=")?;
            let expr = self.expr(0)?;
            Ok(Stmt::Let { name, expr })
        }
    }

    fn scalar(&mut self) -> Parsed<Scalar> {
        let t = self.next();
        match t.value {
            "Min" => Ok(Scalar::Min),
            "Max" => Ok(Scalar::Max),
            "Diff" => Ok(Scalar::Diff),
            _ => Err(Diagnostic::new(t.span, "expected `Min`, `Max` or `Diff`")),
        }
    }

    fn expr(&mut self, depth: usize) -> Parsed<Expr> {
        use ExprKind::*;
        use Projection::*;
        let name = self.identifier()?;
        let mut span = name.span;
        if !self.eat("(") {
            return Ok(name.with(Name(name.value.to_owned())));
        }
        if depth >= MAX_DEPTH {
            return Err(Diagnostic::new(
                span,
                format!("expression exceeds {MAX_DEPTH} nested calls"),
            ));
        }
        let op = name.value;
        if op == "Extrema" {
            self.require("batch")?;
            span.end = self.require(")")?.end;
            return Ok(Spanned { value: Scan, span });
        }
        if matches!(op, "OrderStatistic" | "CountAtLeast" | "SumClamped") {
            self.require("batch")?;
            let obs = if op == "SumClamped" {
                Observation::SumClamped
            } else {
                self.require(",")?;
                let k = self.weight()?.value;
                if op == "OrderStatistic" {
                    Observation::OrderStatistic(k)
                } else {
                    Observation::CountAtLeast(k)
                }
            };
            span.end = self.require(")")?.end;
            return Ok(Spanned {
                value: Root(obs),
                span,
            });
        }
        let arg = Box::new(self.expr(depth + 1)?);
        if let Some((input, steps)) = self.theories.get(op).cloned() {
            span.end = self.require(")")?.end;
            return Ok(Spanned {
                span,
                value: Refine(input, steps, arg),
            });
        }
        let projection = match op {
            "Identity" => Identity,
            "Min" => Min,
            "Max" => Max,
            "Diff" => Diff,
            "Not" => Not,
            "First" => First,
            "Second" => Second,
            "SpreadFlag" | "WithinRange" => {
                self.require(",")?;
                Threshold(self.weight()?.value)
            }
            "Bucket" => {
                self.require(",")?;
                let width = self.weight()?;
                if width.value == 0 {
                    return Err(Diagnostic::new(width.span, "bucket width must be positive"));
                }
                Bucket(width.value)
            }
            "Band" => {
                self.require(",")?;
                let lower = self.weight()?;
                self.require("..")?;
                let upper = self.weight()?;
                if lower.value >= upper.value {
                    return Err(Diagnostic::new(
                        lower.span,
                        "band lower bound must be below its upper bound",
                    )
                    .related(upper.span, "exclusive upper bound"));
                }
                And {
                    at_least: lower.value,
                    below: upper.value,
                }
            }
            "Pair" => {
                self.require(",")?;
                let first = self.scalar()?;
                self.require(",")?;
                Pair(first, self.scalar()?)
            }
            _ => return Err(Diagnostic::new(span, "unknown projection")),
        };
        span.end = self.require(")")?.end;
        let expr = Spanned {
            span,
            value: Project(projection, arg),
        };
        if op == "WithinRange" {
            return Ok(Spanned {
                span,
                value: Project(Not, Box::new(expr)),
            });
        }
        Ok(expr)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const FARM: &str = include_str!("../../examples/farm.pasco");

    #[test]
    fn fixture_retains_policy_and_source_positions() {
        let source = parse(FARM).unwrap();
        assert_eq!(source.name.value, "YardWeighIn");
        assert_eq!(source.width.value, 16);
        assert_eq!(source.fuel.value, 46);
        assert_eq!(source.mode.value, CostMode::Oblivious);
        assert_eq!(source.domains[1].observe.value, Observation::SpreadFlag(10));
        assert_eq!(source.statements.len(), 4);
        assert_eq!(source.objective.value, CostImprovement::Pareto);
        let span = source.objective.span;
        assert_eq!(&FARM[span.start..span.end], "pareto(work, depth)");
        assert_eq!(source.verify.value, 2000);
    }

    #[test]
    fn nested_calls_and_line_comments_preserve_the_original_call_span() {
        let call = "WithinRange(Diff(Extrema(batch)), 65535)";
        for (kind, objective) in [
            ("work", CostImprovement::Work),
            ("depth", CostImprovement::Depth),
        ] {
            let text = format!(
                "service S<1> {{ // owner only
                   grant {{ fuel <= 1; cost adaptive; domain owner {{ observe WithinRange(65535); quota 0 }} }}
                   graph {{ emit owner <- {call}; # no public release
                   }}
                   evolve {{ preserves exact_output; improves {kind}; verify <= 17 }}
                }}"
            );
            let source = parse(&text).unwrap();
            assert_eq!(source.domains.len(), 1);
            assert_eq!(source.mode.value, CostMode::Adaptive);
            assert_eq!(source.objective.value, objective);
            let Stmt::Emit { values, .. } = &source.statements[0] else {
                panic!()
            };
            let ExprKind::Project(Projection::Not, flag) = &values[0].value else {
                panic!()
            };
            assert!(matches!(
                flag.value,
                ExprKind::Project(Projection::Threshold(u16::MAX), _)
            ));
            assert_eq!(&text[flag.span.start..flag.span.end], call);
            assert_eq!(values[0].span, flag.span);
        }
    }

    #[test]
    fn invalid_bands_point_to_both_bounds() {
        for range in ["20..10", "20..20"] {
            let source = FARM.replace("10..20", range);
            let diagnostic = parse(&source).unwrap_err();
            let start = source.find(range).unwrap();
            assert_eq!(
                diagnostic.span,
                Span {
                    start,
                    end: start + 2
                }
            );
            assert_eq!(diagnostic.related[0].0.start, start + 4);
            let report = diagnostic.render("farm.pasco", &source);
            assert!(report.contains("farm.pasco:12:"));
            assert!(report.contains("^^"));
            assert!(report.contains("note: exclusive upper bound"));
        }
    }

    #[test]
    fn malformed_or_incomplete_declarations_never_produce_a_service() {
        for (from, to) in [
            ("10..20", "10..65536"),
            ("10..20", "10..=20"),
            ("2000", "999999999999999999999999999999"),
            ("46", "46kg"),
            ("exact_output", "approximate"),
            ("pareto(work, depth)", "pareto(depth, work)"),
            ("Extrema(batch)", "Extrema(gap)"),
            ("Min(root)", "Unknown(root)"),
            ("verify <= 2000", "verify <= 1 verify <= 2"),
        ] {
            assert!(parse(&FARM.replace(from, to)).is_err(), "{to}");
        }
        assert!(parse(&format!("{FARM} trailing")).is_err());
        let truncated = FARM.trim_end().strip_suffix('}').unwrap();
        assert_eq!(parse(truncated).unwrap_err().span.start, truncated.len());
    }

    #[test]
    fn byte_token_and_nesting_limits_are_inclusive() {
        let text = format!("{FARM}#{}", " ".repeat(MAX_SOURCE - FARM.len() - 1));
        parse(&text).unwrap();
        assert!(parse(&(text + " ")).unwrap_err().message.contains("64 KiB"));
        assert_eq!(lex(&";".repeat(MAX_TOKENS)).unwrap().len(), MAX_TOKENS);
        assert!(
            lex(&";".repeat(MAX_TOKENS + 1))
                .unwrap_err()
                .message
                .contains("tokens")
        );
        let nested = |n| {
            FARM.replace(
                "Min(root)",
                &format!("{}root{}", "Min(".repeat(n), ")".repeat(n)),
            )
        };
        parse(&nested(MAX_DEPTH)).unwrap();
        assert!(
            parse(&nested(MAX_DEPTH + 1))
                .unwrap_err()
                .message
                .contains("nested")
        );
    }

    #[test]
    fn multibyte_errors_use_byte_spans_and_character_columns() {
        let source = "// café\r\n  λ";
        let diagnostic = parse(source).unwrap_err();
        assert_eq!(&source[diagnostic.span.start..diagnostic.span.end], "λ");
        assert_eq!(
            diagnostic.render("s", source),
            "s:2:3: error: unexpected character\n    λ\n    ^"
        );
    }
}
