//! Keep the executable expression distinct from its mathematical test.
//! Both representations are bounded, well-typed postfix programs.
use super::*;

pub(super) const MAX_OPS: usize = 128;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Query {
    Rank(u16),
    Min,
    Max,
    Count(u64),
    Below(u64),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Cmp {
    Ge,
    Gt,
    Lt,
    Le,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Op {
    Const(bool),
    Not,
    And,
    Or,
    Test(Query, Cmp, u64),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Expr {
    pub ops: Vec<Op>,
    pub scalar: Scalar,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(super) struct Atom {
    pub threshold: u64,
    pub needed: u16,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Term {
    Const(bool),
    Not,
    And,
    Or,
    Hit(Atom),
}

impl Cmp {
    fn accepts(self, x: u64, y: u64) -> bool {
        match self {
            Self::Ge => x >= y,
            Self::Gt => x > y,
            Self::Lt => x < y,
            Self::Le => x <= y,
        }
    }
}

// Sealed by this private module. Only these unsigned primitive types can
// back a window. A reading always converts losslessly to u64.
pub trait Reading: Copy + Ord + Into<u64> {
    const MAXIMUM: u64;
    fn low_bits(x: u64) -> Self;
}

impl Reading for u16 {
    const MAXIMUM: u64 = u16::MAX as u64;
    fn low_bits(x: u64) -> Self {
        x as Self
    }
}
impl Reading for u32 {
    const MAXIMUM: u64 = u32::MAX as u64;
    fn low_bits(x: u64) -> Self {
        x as Self
    }
}
impl Reading for u64 {
    const MAXIMUM: u64 = u64::MAX;
    fn low_bits(x: u64) -> Self {
        x
    }
}

// The language bounds every window at 4,096 readings. Accumulating
// indicators in 32 bits lets native 32-bit inputs use packed lanes.
fn count_at_least<T: Reading>(input: &[T], t: u64) -> u64 {
    // When the contract is wider than the buffer, a threshold above the
    // largest possible reading always has zero hits. Mask the total after
    // scanning the full window, including during private rank selection.
    let threshold = T::low_bits(t);
    let hits: u32 = input.iter().map(|&x| u32::from(x >= threshold)).sum();
    u64::from(hits) & 0u64.wrapping_sub(u64::from(t <= T::MAXIMUM))
}

impl Query {
    fn eval<T: Reading>(self, input: &[T], scalar: Scalar) -> u64 {
        match self {
            Self::Min => input.iter().copied().min().map_or(0, Into::into),
            Self::Max => input.iter().copied().max().map_or(0, Into::into),
            Self::Count(t) => count_at_least(input, t),
            Self::Below(t) => input.len() as u64 - count_at_least(input, t),
            Self::Rank(i) => {
                // Greatest t with at least N-i values >= t. Always perform
                // all public bit decisions, including on tied inputs.
                let needed = input.len() as u64 - u64::from(i);
                let mut rank = 0;
                for bit in (0..scalar.bits()).rev() {
                    let t = rank | (1u64 << bit);
                    rank |= u64::from(count_at_least(input, t) >= needed) << bit;
                }
                rank
            }
        }
    }

    fn charge(self, width: usize, scalar: Scalar) -> usize {
        match self {
            Self::Rank(_) => usize::from(scalar.bits()) * (width + 1),
            _ => width,
        }
    }
}

/// Postfix stack packed into a word. Parsing enforces 1..=128 instructions,
/// legal arities and one final result. Both operands are always evaluated.
fn binary(bits: u128, and: bool) -> u128 {
    let left = bits >> 1;
    let result = if and { left & bits } else { left | bits };
    (left & !1) | (result & 1)
}

impl Expr {
    pub(super) fn eval<T: Reading>(&self, input: &[T], _scratch: &mut [u64]) -> bool {
        self.ops.iter().fold(0u128, |s, op| match *op {
            Op::Not => s ^ 1,
            Op::And => binary(s, true),
            Op::Or => binary(s, false),
            Op::Const(b) => (s << 1) | u128::from(b),
            Op::Test(q, cmp, k) => {
                (s << 1) | u128::from(cmp.accepts(q.eval(input, self.scalar), k))
            }
        }) == 1
    }

    pub(super) fn cost(&self, width: usize) -> Cost {
        let mut levels = Vec::<usize>::new();
        let mut work = 0;
        for op in &self.ops {
            let d = match op {
                Op::Test(q, ..) => {
                    let charge = q.charge(width, self.scalar);
                    work += charge;
                    charge + 1
                }
                Op::Const(_) => 0,
                Op::Not => levels.pop().unwrap_or_default() + 1,
                Op::And | Op::Or => {
                    levels
                        .pop()
                        .unwrap_or_default()
                        .max(levels.pop().unwrap_or_default())
                        + 1
                }
            };
            levels.push(d);
        }
        Cost {
            work,
            depth: levels.pop().unwrap_or_default(),
        }
    }

    pub(super) fn normalize(&self, width: usize) -> Vec<Term> {
        let mut terms = Vec::new();
        for op in &self.ops {
            match *op {
                Op::Const(b) => terms.push(Term::Const(b)),
                Op::Not => terms.push(Term::Not),
                Op::And => terms.push(Term::And),
                Op::Or => terms.push(Term::Or),
                Op::Test(q, cmp, value) => {
                    // Canonicalize in a wider domain. MAX + 1 is always representable.
                    let k = u128::from(value) + u128::from(matches!(cmp, Cmp::Gt | Cmp::Le));
                    let mut negate = matches!(cmp, Cmp::Lt | Cmp::Le);
                    let n = width as u128;
                    let (t, needed) = match q {
                        Query::Rank(i) => (k, n - u128::from(i)),
                        Query::Min => (k, n),
                        Query::Max => (k, 1),
                        Query::Count(t) => (u128::from(t), k),
                        Query::Below(t) => {
                            negate = !negate;
                            (u128::from(t), (n + 1).saturating_sub(k))
                        }
                    };
                    let term = if needed == 0 {
                        Term::Const(true)
                    } else if needed > n || t > u128::from(self.scalar.max()) {
                        Term::Const(false)
                    } else if t == 0 {
                        Term::Const(true)
                    } else {
                        Term::Hit(Atom {
                            threshold: t as u64,
                            needed: needed as u16,
                        })
                    };
                    if let Term::Const(b) = term {
                        terms.push(Term::Const(b ^ negate));
                    } else {
                        terms.push(term);
                        if negate {
                            terms.push(Term::Not);
                        }
                    }
                }
            }
        }
        terms
    }
}

pub(super) fn truth(terms: &[Term], test: impl Fn(Atom) -> bool) -> bool {
    terms.iter().fold(0u128, |s, term| match *term {
        Term::Const(b) => (s << 1) | u128::from(b),
        Term::Hit(a) => (s << 1) | u128::from(test(a)),
        Term::Not => s ^ 1,
        Term::And => binary(s, true),
        Term::Or => binary(s, false),
    }) == 1
}
