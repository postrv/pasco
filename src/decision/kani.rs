//! Check the Rust bridge from source comparisons to the atoms replayed by Lean.
use super::Scalar;
use super::expr::{Cmp, Expr, MAX_OPS, Op, Query, Term, truth};

fn parameters() -> (Scalar, u16, Cmp) {
    let (scalar, max) = match kani::any::<u8>() & 3 {
        0 => (Scalar::U16, u64::from(u16::MAX)),
        1 => (Scalar::U32, u64::from(u32::MAX)),
        _ => (Scalar::U64, u64::MAX),
    };
    assert!(scalar.max() == max);
    let width: u16 = kani::any();
    kani::assume(width > 0 && usize::from(width) <= crate::proof::MAX_WIDTH);
    let cmp = match kani::any::<u8>() & 3 {
        0 => Cmp::Ge,
        1 => Cmp::Gt,
        2 => Cmp::Lt,
        _ => Cmp::Le,
    };
    (scalar, width, cmp)
}

fn compare(x: u64, cmp: Cmp, k: u64) -> bool {
    match cmp {
        Cmp::Ge => x >= k,
        Cmp::Gt => x > k,
        Cmp::Lt => x < k,
        Cmp::Le => x <= k,
    }
}

#[kani::proof]
#[kani::unwind(3)]
fn decision_rank_normalization() {
    let (scalar, width, cmp) = parameters();
    let i: u16 = kani::any();
    kani::assume(i < width);
    let (query, index) = match kani::any::<u8>() & 3 {
        0 => (Query::Min, 0),
        1 => (Query::Max, width - 1),
        _ => (Query::Rank(i), i),
    };
    let [rank, k]: [u64; 2] = kani::any();
    kani::assume(rank <= scalar.max() && k <= scalar.max());
    let expr = Expr {
        scalar,
        ops: vec![Op::Test(query, cmp, k)],
    };
    // Lean's rank theorem interprets exactly this cutoff at the chosen rank.
    let result = truth(&expr.normalize(width.into()), |atom| {
        assert!(atom.needed == width - index);
        assert!(atom.threshold > 0 && atom.threshold <= scalar.max());
        rank >= atom.threshold
    });
    assert!(result == compare(rank, cmp, k));
}

#[kani::proof]
#[kani::unwind(3)]
fn decision_count_normalization() {
    let (scalar, width, cmp) = parameters();
    let [threshold, k]: [u64; 2] = kani::any();
    let count: u16 = kani::any();
    kani::assume(threshold <= scalar.max() && count <= width);
    kani::assume(threshold != 0 || count == width);
    let (query, value) = if kani::any() {
        (Query::Below(threshold), width - count)
    } else {
        (Query::Count(threshold), count)
    };
    let expr = Expr {
        scalar,
        ops: vec![Op::Test(query, cmp, k)],
    };
    let result = truth(&expr.normalize(width.into()), |atom| {
        assert!(atom.threshold == threshold && threshold > 0);
        assert!(atom.needed > 0 && atom.needed <= width);
        count >= atom.needed
    });
    assert!(result == compare(value.into(), cmp, k));
}

#[kani::proof]
#[kani::unwind(9)]
fn decision_postfix_stack() {
    // Reduce the top pair with two live values below it, then mix both
    // operators with a negation. Check against ordinary Boolean operations.
    let [a, b, c, d]: [bool; 4] = kani::any();
    let [first, second, third]: [bool; 3] = kani::any();
    let op = |and| if and { Term::And } else { Term::Or };
    let terms = [
        Term::Const(a),
        Term::Const(b),
        Term::Const(c),
        Term::Const(d),
        op(first),
        Term::Not,
        op(second),
        op(third),
    ];
    let inner = !(if first { c && d } else { c || d });
    let mid = if second { b && inner } else { b || inner };
    let expected = if third { a && mid } else { a || mid };
    assert!(truth(&terms, |_| unreachable!()) == expected);
}

#[kani::proof]
#[kani::unwind(129)]
fn decision_postfix_depth() {
    // 64 pushes, 63 reductions and one NOT reach both PDC1 limits.
    // Every bit must survive until its turn to be consumed.
    let bits: u64 = kani::any();
    let mut terms = [Term::Or; MAX_OPS];
    for (i, term) in terms[..64].iter_mut().enumerate() {
        *term = Term::Const(bits & (1 << i) != 0);
    }
    terms[MAX_OPS - 1] = Term::Not;
    assert!(truth(&terms, |_| unreachable!()) == (bits == 0));
}
