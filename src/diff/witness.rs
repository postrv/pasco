//! Refutation by construction. Each probe is a compact representation of a
//! sorted, nonempty batch. Materialize only a real disagreement. Agreement on
//! any collection of these probes is never accepted as proof.

use crate::contract::{Observation, Value};
use crate::proof::VerifyFuel;

#[derive(Clone, Copy)]
struct Probe {
    width: usize,
    lo: u16,
    hi: u16,
    low_count: usize,
}

impl Probe {
    fn constant(width: usize, value: u16) -> Self {
        Self {
            width,
            lo: value,
            hi: value,
            low_count: width,
        }
    }

    // Exactly 'zeros' low values, then all high values. In a singleton
    // there is no spread, even if the proposed gap is nonzero.
    fn split(width: usize, zeros: usize, high: u16) -> Self {
        if zeros == 0 {
            return Self::constant(width, high);
        }
        if zeros >= width {
            return Self::constant(width, 0);
        }
        Self {
            width,
            lo: 0,
            hi: high,
            low_count: zeros,
        }
    }

    fn evaluate(self, obs: Observation) -> Option<Value> {
        let Self {
            width,
            lo,
            hi,
            low_count,
        } = self;
        let high_count = width - low_count;
        match obs {
            Observation::OrderStatistic(i) => Some(Value::Weight(if usize::from(i) < low_count {
                lo
            } else {
                hi
            })),
            Observation::CountAtLeast(t) => {
                let n = if lo >= t {
                    width
                } else if hi >= t {
                    high_count
                } else {
                    0
                };
                Some(Value::Count(n as u16))
            }
            Observation::SumClamped => {
                // The frontend bounds width at 4096. The largest sum fits u32.
                let sum = low_count as u32 * u32::from(lo) + high_count as u32 * u32::from(hi);
                Some(Value::Sum(sum.min(u32::from(u16::MAX)) as u16))
            }
            _ => obs.evaluate_endpoints_gap(lo, hi, hi - lo),
        }
    }

    fn readings(self) -> Vec<u64> {
        (0..self.width)
            .map(|i| u64::from(if i < self.low_count { self.lo } else { self.hi }))
            .collect()
    }
}

// A rank changes at its index in a binary batch. Count predicates change
// on constant batches crossing the threshold. Spread flags, bands and
// buckets have their first distinguishing gaps at parameter boundaries.
fn boundaries(width: usize, obs: Observation) -> [Option<Probe>; 2] {
    use Observation::*;
    let gap = |k| Some(Probe::split(width, 1, k));
    match obs {
        OrderStatistic(i) => [Some(Probe::split(width, usize::from(i) + 1, 1)), None],
        CountAtLeast(k) => [Some(Probe::constant(width, k)), None],
        SpreadFlag(k) | WithinRange(k) | SpreadBucket(k) => [gap(k), None],
        SpreadBand { at_least, below } => [gap(at_least), gap(below)],
        _ => [None, None],
    }
}

pub(super) enum Outcome {
    Different(Vec<u64>, Value, Value),
    Unresolved,
    Exhausted,
}

pub(super) fn search(
    width: usize,
    old: Observation,
    new: Observation,
    fuel: &mut VerifyFuel,
) -> Outcome {
    let basic = [
        Probe::constant(width, 0),
        Probe::constant(width, 1),
        Probe::split(width, 1, 1),
        Probe::split(width, width - 1, 1),
    ];
    let cuts = [old, new]
        .into_iter()
        .flat_map(|o| boundaries(width, o))
        .flatten();
    for probe in basic.into_iter().chain(cuts) {
        if fuel.reserve(&[1]).is_err() {
            return Outcome::Exhausted;
        }
        if let (Some(a), Some(b)) = (probe.evaluate(old), probe.evaluate(new))
            && a != b
        {
            return Outcome::Different(probe.readings(), a, b);
        }
    }
    Outcome::Unresolved
}
