//! Parse a small total language. Predicates only reference earlier names.
//! Monitor edges may refer forward to other nodes in a bounded table.
//! Expansion, nesting, literals and token counts have independent bounds.
mod monitor;

use super::temporal::{Action, Choice, Node, Rule, Signal, Spec};
use super::*;
use std::collections::{BTreeMap, BTreeSet};

type Names = BTreeMap<String, Expr>;
type Res<T> = Result<T, String>;

#[derive(Clone, Copy)]
struct Token<'a> {
    text: &'a str,
    start: usize,
}

struct Parser<'a> {
    source: &'a str,
    tokens: Vec<Token<'a>>,
    pos: usize,
    scalar: Scalar,
    unit: String,
    width: usize,
    names: Names,
}

fn diagnostic(source: &str, start: usize, reason: &str) -> String {
    let before = source.get(..start).unwrap_or_default();
    let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
    let column = before
        .rsplit('\n')
        .next()
        .unwrap_or_default()
        .chars()
        .count()
        + 1;
    format!("line {line}, column {column}, byte {start}: {reason}")
}

/// Both dispatch and parsing consume this bounded stream. Dispatch stops
/// at the first two fields so errors in the body reach the right parser.
struct Lexer<'a> {
    source: &'a str,
    rest: &'a str,
    count: usize,
}

impl<'a> Lexer<'a> {
    fn new(source: &'a str) -> Res<Self> {
        if source.len() > crate::frontend::MAX_SOURCE {
            return Err("source exceeds 64 KiB".into());
        }
        Ok(Self {
            source,
            rest: source,
            count: 0,
        })
    }

    fn next_token(&mut self) -> Res<Option<Token<'a>>> {
        let mut rest = self.rest;
        while let Some(first) = rest.as_bytes().first() {
            if first.is_ascii_whitespace() {
                rest = rest.trim_start_matches(|c: char| c.is_ascii_whitespace());
                continue;
            }
            if rest.starts_with("//") || *first == b'#' {
                rest = rest.split_once('\n').map_or("", |(_, tail)| tail);
                continue;
            }
            let start = self.source.len() - rest.len();
            if self.count >= 4096 {
                return Err(diagnostic(self.source, start, "exceeded 4096 tokens"));
            }
            let n = if first.is_ascii_alphanumeric() || *first == b'_' {
                rest.bytes()
                    .take_while(|x| x.is_ascii_alphanumeric() || *x == b'_')
                    .count()
            } else if ["<=", ">=", "<-", "&&", "||", "==", "!="]
                .iter()
                .any(|op| rest.starts_with(op))
            {
                2
            } else if b"{}():,;!<>=".contains(first) {
                1
            } else {
                let ch = rest.chars().next().ok_or("bad token")?;
                return Err(diagnostic(
                    self.source,
                    start,
                    &format!("unexpected character {ch:?}"),
                ));
            };
            let (text, tail) = rest.split_at_checked(n).ok_or("bad token")?;
            if text.len() > 96 {
                return Err(diagnostic(self.source, start, "token exceeds 96 bytes"));
            }
            self.rest = tail;
            self.count += 1;
            return Ok(Some(Token { text, start }));
        }
        Ok(None)
    }

    fn decision_header(mut self) -> Res<bool> {
        while let Some(token) = self.next_token()? {
            if token.text == "{" {
                return Ok(self.next_token()?.is_some_and(|t| t.text == "input")
                    && self.next_token()?.is_some_and(|t| t.text == "batch"));
            }
        }
        Ok(false)
    }
}

pub(super) fn is_decision(source: &str) -> bool {
    Lexer::new(source)
        .and_then(Lexer::decision_header)
        .unwrap_or(false)
}

impl<'a> Parser<'a> {
    fn new(source: &'a str) -> Res<Self> {
        let mut lexer = Lexer::new(source)?;
        let mut tokens = Vec::new();
        while let Some(token) = lexer.next_token()? {
            tokens.push(token);
        }
        Ok(Self {
            source,
            tokens,
            pos: 0,
            scalar: Scalar::U16,
            unit: String::new(),
            width: 0,
            names: Names::new(),
        })
    }
    fn peek(&self) -> &'a str {
        self.tokens.get(self.pos).map_or("", |t| t.text)
    }
    fn start(&self) -> usize {
        self.tokens
            .get(self.pos)
            .map_or(self.source.len(), |t| t.start)
    }
    fn err(&self, reason: &str) -> String {
        diagnostic(self.source, self.start(), reason)
    }
    fn eat(&mut self, s: &str) -> bool {
        if self.peek() == s {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn expect(&mut self, s: &str) -> Res<()> {
        self.eat(s)
            .then_some(())
            .ok_or_else(|| self.err(&format!("expected '{s}'")))
    }
    fn finish(&self) -> Res<()> {
        if !self.peek().is_empty() {
            return Err(self.err("unexpected trailing tokens"));
        }
        Ok(())
    }
    fn name(&mut self) -> Res<String> {
        let name = self.peek();
        if !name.as_bytes().first().is_some_and(u8::is_ascii_alphabetic)
            || matches!(
                name,
                "true"
                    | "false"
                    | "batch"
                    | "law"
                    | "theory"
                    | "implement"
                    | "Min"
                    | "Max"
                    | "CountAtLeast"
                    | "CountBelow"
                    | "OrderStatistic"
            )
        {
            return Err(self.err("expected a non-reserved identifier"));
        }
        self.pos += 1;
        Ok(name.to_owned())
    }
    fn literal(&mut self, measured: bool) -> Res<u64> {
        let t = self.peek();
        let n = t.bytes().take_while(u8::is_ascii_digit).count();
        let (digits, unit) = t.split_at_checked(n).ok_or("integer")?;
        let expected = if measured {
            unit_suffix(&self.unit)
        } else {
            ""
        };
        if unit != expected {
            return Err(self.err(&format!(
                "wrong unit, expected an integer with suffix '{expected}'"
            )));
        }
        let val = digits
            .parse::<u64>()
            .map_err(|_| self.err("expected an unsigned integer within u64"))?;
        if measured && val > self.scalar.max() {
            return Err(self.err("literal exceeds the input type"));
        }
        self.pos += 1;
        Ok(val)
    }
    fn bounded(&mut self, max: usize) -> Res<usize> {
        let v = self.literal(false)?;
        if v > max as u64 {
            return Err(self.err(&format!("value exceeds {max}")));
        }
        Ok(v as usize)
    }
    fn positive(&mut self) -> Res<u64> {
        let v = self.literal(false)?;
        if v == 0 {
            return Err(self.err("expected a positive integer"));
        }
        Ok(v)
    }
    fn input(&mut self) -> Res<()> {
        self.expect("input")?;
        self.expect("batch")?;
        self.expect(":")?;
        self.expect("Batch")?;
        self.expect("<")?;
        let first = self.name()?;
        self.scalar = if let Some(s) = Scalar::parse(&first) {
            s
        } else {
            self.unit = first;
            if self.eat(":") {
                Scalar::parse(&self.name()?).ok_or_else(|| self.err("expected u16, u32 or u64"))?
            } else {
                Scalar::U16
            }
        };
        self.expect(",")?;
        self.width = self.bounded(crate::proof::MAX_WIDTH)?;
        if self.width == 0 {
            return Err(self.err("empty batch"));
        }
        self.expect(">")?;
        self.eat(";");
        Ok(())
    }

    fn comparison(&mut self) -> Res<Vec<Op>> {
        let function = self.peek();
        self.pos += 1;
        self.expect("(")?;
        self.expect("batch")?;
        let q = match function {
            "Min" => Query::Min,
            "Max" => Query::Max,
            "OrderStatistic" => {
                self.expect(",")?;
                Query::Rank(self.bounded(self.width - 1)? as u16)
            }
            "CountAtLeast" | "CountBelow" => {
                self.expect(",")?;
                let t = self.literal(true)?;
                if function == "CountAtLeast" {
                    Query::Count(t)
                } else {
                    Query::Below(t)
                }
            }
            _ => return Err(self.err("expected a comparison")),
        };
        self.expect(")")?;
        let cmp = self.peek();
        if !matches!(cmp, "<" | "<=" | ">" | ">=" | "==" | "!=") {
            return Err(self.err("expected a comparator"));
        }
        self.pos += 1;
        let k = self.literal(!matches!(q, Query::Count(_) | Query::Below(_)))?;
        Ok(match cmp {
            "==" => vec![Op::Test(q, Cmp::Ge, k), Op::Test(q, Cmp::Le, k), Op::And],
            "!=" => vec![Op::Test(q, Cmp::Lt, k), Op::Test(q, Cmp::Gt, k), Op::Or],
            ">=" => vec![Op::Test(q, Cmp::Ge, k)],
            ">" => vec![Op::Test(q, Cmp::Gt, k)],
            "<=" => vec![Op::Test(q, Cmp::Le, k)],
            _ => vec![Op::Test(q, Cmp::Lt, k)],
        })
    }

    fn expr(&mut self) -> Res<Expr> {
        let ops = self.boolean(0, 0)?;
        let expr = Expr {
            ops,
            scalar: self.scalar,
        };
        if expr.normalize(self.width).len() > MAX_OPS {
            return Err(self.err("normalized expression exceeds 128 operations"));
        }
        Ok(expr)
    }
    fn boolean(&mut self, prec: u8, depth: u8) -> Res<Vec<Op>> {
        if depth >= 32 {
            return Err(self.err("expression nesting exceeds 32"));
        }
        let mut ops = match self.peek() {
            "(" => {
                self.pos += 1;
                let sub = self.boolean(0, depth + 1)?;
                self.expect(")")?;
                sub
            }
            "!" => {
                self.pos += 1;
                let mut sub = self.boolean(3, depth + 1)?;
                sub.push(Op::Not);
                sub
            }
            "true" | "false" => {
                let b = self.peek() == "true";
                self.pos += 1;
                vec![Op::Const(b)]
            }
            "Min" | "Max" | "OrderStatistic" | "CountAtLeast" | "CountBelow" => {
                self.comparison()?
            }
            other => {
                let named = self
                    .names
                    .get(other)
                    .ok_or_else(|| self.err("expected a known predicate or bounded comparison"))?;
                self.pos += 1;
                named.ops.clone()
            }
        };
        loop {
            if ops.len() > MAX_OPS {
                return Err(self.err("expanded expression exceeds 128 operations"));
            }
            let (p, op) = match self.peek() {
                "||" => (1, Op::Or),
                "&&" => (2, Op::And),
                _ => break,
            };
            if p <= prec {
                break;
            }
            self.pos += 1;
            ops.extend(self.boolean(p, depth + 1)?);
            ops.push(op);
        }
        Ok(ops)
    }

    fn grant(&mut self) -> Res<(usize, WindowPolicy, Vec<Domain>)> {
        self.expect("grant")?;
        self.expect("{")?;
        self.expect("fuel")?;
        self.expect("<=")?;
        let fuel = self.bounded(u32::MAX as usize)?;
        self.eat(";");
        self.expect("cost")?;
        self.expect("oblivious")?;
        self.eat(";");
        let mut window = WindowPolicy::default();
        if self.eat("window") {
            self.expect("disjoint")?;
            window.disjoint = true;
            self.eat(";");
        }
        if self.eat("cadence") {
            self.expect("fixed")?;
            window.cadence = Some(if self.eat("(") {
                let t = self.positive()?;
                self.expect(")")?;
                t
            } else {
                1
            });
            self.eat(";");
        }
        if self.eat("budget") {
            window.budget = Some(self.positive()?);
            self.eat(";");
        }
        let mut domains = Vec::<Domain>::new();
        let mut count = 0;
        while self.eat("domain") {
            let name = self.name()?;
            if domains.len() >= 16 || domains.iter().any(|d| d.name == name) {
                return Err(self.err("expected at most 16 distinct domains"));
            }
            self.expect("{")?;
            self.expect("observe")?;
            let mut views = Vec::new();
            loop {
                count += 1;
                if count > 64 {
                    return Err(self.err("at most 64 authorized views"));
                }
                views.push(self.expr()?);
                if !self.eat(",") {
                    break;
                }
            }
            self.eat(";");
            self.expect("quota")?;
            let quota = self.bounded(64)?;
            self.eat(";");
            self.expect("}")?;
            self.eat(";");
            domains.push(Domain { name, quota, views });
        }
        if domains.is_empty() {
            return Err(self.err("expected a domain"));
        }
        self.expect("}")?;
        Ok((fuel, window, domains))
    }
    fn evolution(&mut self) -> Res<(CostImprovement, usize)> {
        self.expect("evolve")?;
        self.expect("{")?;
        self.expect("preserves")?;
        self.expect("exact_output")?;
        self.eat(";");
        self.expect("improves")?;
        let objective = if self.eat("work") {
            CostImprovement::Work
        } else if self.eat("depth") {
            CostImprovement::Depth
        } else {
            self.expect("pareto")?;
            self.expect("(")?;
            self.expect("work")?;
            self.expect(",")?;
            self.expect("depth")?;
            self.expect(")")?;
            CostImprovement::Pareto
        };
        self.eat(";");
        self.expect("verify")?;
        self.expect("<=")?;
        let limit = self.bounded(crate::frontend::MAX_VERIFY)?;
        self.eat(";");
        self.expect("}")?;
        Ok((objective, limit))
    }
}

pub(super) fn unit_suffix(unit: &str) -> &str {
    match unit {
        "Milliseconds" => "ms",
        "Microseconds" => "us",
        "Seconds" => "s",
        _ => unit,
    }
}

pub(super) fn law(source: &str) -> Res<Decision> {
    let mut p = Parser::new(source)?;
    let decision = service(&mut p)?;
    p.finish()?;
    Ok(decision)
}

/// An explicit temporal parse shares all source and token limits across
/// the service and the owner monitor. Ordinary decision admission still
/// requires end-of-input immediately after the service.
pub(super) fn sensor(source: &str) -> Res<(Decision, Option<Spec>)> {
    let mut p = Parser::new(source)?;
    let decision = service(&mut p)?;
    let spec = match p.peek() {
        "monitor" => Some(p.monitor_spec()?),
        "compose" => Some(p.composition()?),
        _ => None,
    };
    p.finish()?;
    Ok((decision, spec))
}

pub(super) fn strategy(source: &str, spec: &Spec) -> Res<Vec<[Choice; 3]>> {
    let mut p = Parser::new(source)?;
    let choices = p.strategy_body(spec)?;
    p.finish()?;
    Ok(choices)
}

fn service(p: &mut Parser<'_>) -> Res<Decision> {
    p.expect("service")?;
    let name = p.name()?;
    let hint = if p.eat("<") {
        let n = p.bounded(crate::proof::MAX_WIDTH)?;
        p.expect(">")?;
        Some(n)
    } else {
        None
    };
    p.expect("{")?;
    p.input()?;
    if hint.is_some_and(|v| v != p.width) {
        return Err(p.err("conflicting input widths"));
    }
    let mut theories = Names::new();
    while p.eat("theory") {
        let key = p.name()?;
        if p.names.len() >= 64 || p.names.contains_key(&key) {
            return Err(p.err("duplicate theory or declaration limit exceeded"));
        }
        p.expect("{")?;
        p.expect("law")?;
        p.expect("=")?;
        let reference = p.expr()?;
        p.eat(";");
        p.expect("implement")?;
        p.expect("=")?;
        std::mem::swap(&mut p.names, &mut theories);
        let plan = p.expr()?;
        std::mem::swap(&mut p.names, &mut theories);
        p.eat(";");
        p.expect("}")?;
        p.eat(";");
        p.names.insert(key.clone(), reference);
        theories.insert(key, plan);
    }
    while p.eat("law") {
        let key = p.name()?;
        if p.names.len() >= 64 || p.names.contains_key(&key) {
            return Err(p.err("expected at most 64 distinct predicates"));
        }
        p.expect("=")?;
        let value = p.expr()?;
        p.eat(";");
        p.names.insert(key, value);
    }
    let (fuel, window, domains) = p.grant()?;
    let mut slots = Vec::new();
    while p.eat("emit") {
        let recipient = p.name()?;
        let domain = domains
            .iter()
            .position(|d| d.name == recipient)
            .ok_or_else(|| p.err("unknown recipient"))?;
        p.expect("<-")?;
        loop {
            if slots.len() >= 64 {
                return Err(p.err("at most 64 slots"));
            }
            let name = p.name()?;
            let expr = p
                .names
                .get(&name)
                .ok_or_else(|| p.err("unknown law"))?
                .clone();
            slots.push(Slot {
                name,
                domain,
                law: expr.clone(),
                expr,
            });
            if !p.eat(",") {
                break;
            }
        }
        p.eat(";");
    }
    if slots.is_empty() {
        return Err(p.err("expected an emitted law"));
    }
    let (objective, verify) = p.evolution()?;
    p.expect("}")?;
    Ok(Decision {
        name,
        scalar: p.scalar,
        unit: std::mem::take(&mut p.unit),
        width: p.width,
        domains,
        slots,
        verify,
        fuel,
        window,
        objective,
        names: std::mem::take(&mut p.names),
        theories,
    })
}

/// A candidate may only replace named output implementations. References
/// in its RHS always resolve against the independently compiled owner file.
pub(super) fn implementation(law: &Decision, source: &str) -> Res<Decision> {
    let mut p = Parser::new(source)?;
    p.scalar = law.scalar;
    p.unit = law.unit.clone();
    p.width = law.width;
    p.names = law.names.clone();
    p.names.extend(law.theories.clone());
    let mut candidate = law.clone();
    let mut seen = BTreeSet::new();
    while p.eat("implement") {
        let name = p.name()?;
        if !seen.insert(name.clone()) || !law.slots.iter().any(|s| s.name == name) {
            return Err(p.err("duplicate or unbound implementation"));
        }
        p.expect("=")?;
        let expr = p.expr()?;
        for slot in candidate.slots.iter_mut().filter(|s| s.name == name) {
            slot.expr = expr.clone();
        }
        p.eat(";");
    }
    if !p.peek().is_empty() || law.slots.iter().any(|s| !seen.contains(&s.name)) {
        return Err(p.err("expected one implementation per emitted name and no owner declarations"));
    }
    Ok(candidate)
}
