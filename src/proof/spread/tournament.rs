//! Lower an exact, already verified public tournament schedule. The
//! certificate and the execution charge still describe each comparison.
use super::{RunError, Step, Step::Compare};

// Shared by the proposer and the recognizer. Both bound width by MAX_WIDTH.
// The last block at any level can be shorter than its left neighbour.
pub(crate) fn tournament_steps(width: usize) -> impl Iterator<Item = Step> {
    let pairs = (1..width).step_by(2).map(|i| Compare(i - 1, i));
    let levels = std::iter::successors(Some(2usize), |half| half.checked_mul(2))
        .take_while(move |&half| half < width);
    pairs.chain(levels.flat_map(move |half| {
        (half..width).step_by(2 * half).flat_map(move |mid| {
            [
                Compare(mid - half, mid),
                Compare(mid - 1, (mid + half).min(width) - 1),
            ]
        })
    }))
}

pub(crate) fn is_tournament(width: usize, program: &[Step]) -> bool {
    tournament_steps(width).eq(program.iter().copied())
}

type Ends = (u16, u16);

#[inline]
fn pair(a: u16, b: u16) -> Ends {
    (a.min(b), a.max(b))
}

// Each block only feeds its two outer wires to the next level. The
// opposite outputs of these two comparisons have no consumers.
#[inline]
fn merge((al, ah): Ends, (bl, bh): Ends) -> Ends {
    (al.min(bl), ah.max(bh))
}

#[inline]
fn four(a: u16, b: u16, c: u16, d: u16) -> Ends {
    merge(pair(a, b), pair(c, d))
}

// Keep the complete-block reduction separate so LLVM can vectorize
// the two trees without including the dynamic tail.
#[inline(never)]
fn block16(&[a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p]: &[u16; 16]) -> Ends {
    let left = merge(four(a, b, c, d), four(e, f, g, h));
    let right = merge(four(i, j, k, l), four(m, n, o, p));
    merge(left, right)
}

#[inline]
pub(super) fn execute(wires: &[u16]) -> Result<Ends, RunError> {
    reduce(wires).ok_or(RunError::InvalidProgram)
}

#[inline]
fn reduce(wires: &[u16]) -> Option<Ends> {
    match *wires {
        [] => None,
        [a] => Some((a, a)),
        [a, b] => Some(pair(a, b)),
        [a, b, c, d] => Some(four(a, b, c, d)),
        [a, b, c, d, e, f, g, h] => Some(merge(four(a, b, c, d), four(e, f, g, h))),
        _ => match wires.as_chunks::<16>() {
            ([a], []) => Some(block16(a)),
            ([a, b], []) => Some(merge(block16(a), block16(b))),
            ([a, b, c, d], []) => Some(merge(
                merge(block16(a), block16(b)),
                merge(block16(c), block16(d)),
            )),
            _ => split(wires),
        },
    }
}

fn split(wires: &[u16]) -> Option<Ends> {
    // At each level the left child is complete. The final block on the
    // right can be short. Recursion depth is bounded by log2(MAX_WIDTH).
    let half = wires.len().checked_next_power_of_two()? / 2;
    let (left, right) = wires.split_at_checked(half)?;
    let (lo, hi) = reduce(left)?;
    if let &[x] = right {
        // With a singleton the comparison against hi reads the high
        // output of the comparison against lo on that same wire.
        let (lo, next) = pair(lo, x);
        return Some((lo, hi.max(next)));
    }
    Some(merge((lo, hi), reduce(right)?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof::spread::{Endpoints, Step::Probe, propose_width, verify_dynamic};
    use crate::proof::{MAX_WIDTH, VerifyFuel};
    use crate::{Arena, Fuel, contract::CostMode};

    #[test]
    fn every_binary_input_of_a_complete_block() {
        for bits in 0..=u16::MAX {
            let input: [u16; 16] = std::array::from_fn(|i| (bits >> i) & 1);
            let expected = (u16::from(bits == u16::MAX), u16::from(bits != 0));
            assert_eq!(execute(&input), Ok(expected));
        }
    }

    #[test]
    fn reductions_match_the_wire_program_including_short_final_blocks() {
        let boundaries = (7..=12).flat_map(|level| {
            let width = 1 << level;
            [width - 1, width, width + 1]
        });
        for n in (1..=96).chain(boundaries).filter(|&n| n <= MAX_WIDTH) {
            let program: Vec<_> = tournament_steps(n).collect();
            let claims = propose_width(n, &program).unwrap();
            let charge = n + program.len();
            let mut budget = VerifyFuel::new(2 * charge);
            let plan = Endpoints::<0>::verify_width(n, &program, &claims, &mut budget).unwrap();
            let flag =
                verify_dynamic::<0>(n, 10, CostMode::Oblivious, &program, &claims, &mut budget)
                    .unwrap();
            assert!(plan.tournament && flag.tournament);
            assert_eq!(budget.remaining(), 0);
            let mut arena = Arena::try_new(n).unwrap();
            for mut input in [
                (0..n)
                    .map(|i| (i as u16).wrapping_mul(40503))
                    .collect::<Vec<_>>(),
                vec![u16::MAX; n],
                (0..n).rev().map(|i| i as u16).collect(),
            ] {
                // Independent compare-swap interpreter, including dead wires.
                let mut wires = input.clone();
                for &op in &program {
                    let Compare(i, j) = op else { unreachable!() };
                    if wires[i] > wires[j] {
                        wires.swap(i, j);
                    }
                }
                let expected = (wires[0], wires[n - 1]);
                let mut fuel = Fuel::new(2 * charge);
                assert_eq!(plan.run_slice(&input, None, &mut fuel), Ok(expected));
                assert_eq!(
                    flag.run_slice(&input, Some(&mut arena), &mut fuel),
                    Ok(expected.1 - expected.0 >= 10)
                );
                assert_eq!(fuel.remaining(), 0);
                input.sort_unstable();
                assert_eq!(expected, (input[0], input[n - 1]));
            }
        }
    }

    #[test]
    fn only_the_exact_fixed_schedule_uses_the_reduction() {
        let mut program: Vec<_> = tournament_steps(16).collect();
        let mut budget = VerifyFuel::new(200);
        let claims = propose_width(16, &program).unwrap();
        let flag =
            verify_dynamic::<16>(16, 10, CostMode::Oblivious, &program, &claims, &mut budget)
                .unwrap();
        let mut short = Fuel::new(flag.max_fuel() - 1);
        let mut small = Arena::try_new(15).unwrap();
        assert_eq!(
            flag.run_slice(&[42; 16], Some(&mut small), &mut short),
            Err(RunError::AllocationFailed)
        );
        assert!(matches!(
            flag.run_slice(&[42; 16], None, &mut short),
            Err(RunError::Fuel(_))
        ));
        assert_eq!(short.remaining(), 37);
        let adaptive =
            verify_dynamic::<16>(16, 10, CostMode::Adaptive, &program, &claims, &mut budget)
                .unwrap();
        assert!(!adaptive.tournament);
        assert!(matches!(
            adaptive.run_slice(&[42; 16], None, &mut short),
            Err(RunError::Fuel(_))
        ));
        assert_eq!(short.remaining(), 0);

        program.swap(0, 1);
        let reordered = Endpoints::<16>::verify(&program, &claims, &mut budget).unwrap();
        assert!(!reordered.tournament);
        assert_eq!(reordered.run(&[42; 16], &mut Fuel::new(38)), Ok((42, 42)));
        program.swap(0, 1);
        program.push(Probe(0, 15));
        assert!(!is_tournament(16, &program));
    }
}
