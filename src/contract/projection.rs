//! Every projection reads a single parent observation. No instruction can
//! revisit the batch or combine observations from two different grants.

/// The meaning of a result, including parameters that its Rust value omits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Observation {
    Extrema,
    /// A disclosure ceiling for a whole multiset. Each emitted rank is
    /// represented separately by an OrderStatistic node.
    Sorted,
    OrderStatistic(u16),
    CountAtLeast(u16),
    SumClamped,
    MinWeight,
    MaxWeight,
    Difference,
    SpreadFlag(u16),
    WithinRange(u16),
    SpreadBucket(u16),
    SpreadBand {
        at_least: u16,
        below: u16,
    },
    Pair(Scalar, Scalar),
}

impl Observation {
    // Only for checked paths rooted at a single Extrema. No aggregate
    // or rank is determined by this pair in the general case.
    #[inline(always)]
    pub(crate) fn evaluate_endpoints_gap(self, lo: u16, hi: u16, gap: u16) -> Option<Value> {
        Some(match self {
            Self::Extrema => Value::Extrema(lo, hi),
            Self::MinWeight => Value::Weight(lo),
            Self::MaxWeight => Value::Weight(hi),
            Self::Difference => Value::Difference(gap),
            Self::SpreadFlag(k) => Value::Flag(gap >= k),
            Self::WithinRange(k) => Value::Flag(gap < k),
            Self::SpreadBucket(w) => Value::Bucket(gap.checked_div(w)?),
            Self::SpreadBand { at_least, below } => Value::Flag((gap >= at_least) & (gap < below)),
            Self::Pair(a, b) => Value::Pair(a.read_gap(lo, hi, gap), b.read_gap(lo, hi, gap)),
            Self::Sorted | Self::OrderStatistic(_) | Self::CountAtLeast(_) | Self::SumClamped => {
                return None;
            }
        })
    }

    #[inline]
    pub(crate) fn is_endpoint_derived(self) -> bool {
        !matches!(
            self,
            Self::Sorted | Self::OrderStatistic(_) | Self::CountAtLeast(_) | Self::SumClamped
        )
    }
}

/// Components that can be computed together from the same extrema.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scalar {
    Min,
    Max,
    Diff,
}

impl Scalar {
    fn observation(self) -> Observation {
        match self {
            Self::Min => Observation::MinWeight,
            Self::Max => Observation::MaxWeight,
            Self::Diff => Observation::Difference,
        }
    }

    #[inline(always)]
    fn read(self, lo: u16, hi: u16) -> u16 {
        match self {
            Self::Min => lo,
            Self::Max => hi,
            Self::Diff => hi.abs_diff(lo),
        }
    }

    #[inline(always)]
    fn read_gap(self, lo: u16, hi: u16, gap: u16) -> u16 {
        match self {
            Self::Min => lo,
            Self::Max => hi,
            Self::Diff => gap,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Value {
    Extrema(u16, u16),
    Weight(u16),
    Count(u16),
    Sum(u16),
    Difference(u16),
    Flag(bool),
    Bucket(u16),
    Pair(u16, u16),
}

impl Value {
    fn matches(self, observation: Observation) -> bool {
        use Observation as O;
        match (self, observation) {
            (Self::Extrema(lo, hi), O::Extrema) => lo <= hi,
            (Self::Weight(_), O::MinWeight | O::MaxWeight | O::OrderStatistic(_))
            | (Self::Count(_), O::CountAtLeast(_))
            | (Self::Sum(_), O::SumClamped)
            | (Self::Difference(_), O::Difference)
            | (Self::Flag(_), O::SpreadFlag(_) | O::WithinRange(_) | O::SpreadBand { .. })
            | (Self::Bucket(_), O::SpreadBucket(_))
            | (Self::Pair(..), O::Pair(..)) => true,
            _ => false,
        }
    }

    fn spread(self) -> Option<u16> {
        match self {
            Self::Extrema(lo, hi) => hi.checked_sub(lo),
            Self::Difference(d) => Some(d),
            _ => None,
        }
    }
}

/// A single step of a derivation. Threshold means spread ≥ K and its
/// negation means spread < K. A band includes its lower bound only.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Projection {
    Identity,
    Min,
    Max,
    Diff,
    Threshold(u16),
    Bucket(u16),
    Not,
    And { at_least: u16, below: u16 },
    Pair(Scalar, Scalar),
    First,
    Second,
}

impl Projection {
    /// Compute the precise child observation from the parent and instruction.
    pub fn output(self, parent: Observation) -> Option<Observation> {
        use Observation as O;
        match (self, parent) {
            (_, O::Sorted) => None,
            (_, O::SpreadBucket(0)) => None,
            (_, O::SpreadBand { at_least, below }) if at_least >= below => None,
            (Self::Identity, obs) => Some(obs),
            (Self::Min, O::Extrema) => Some(O::MinWeight),
            (Self::Max, O::Extrema) => Some(O::MaxWeight),
            (Self::Diff, O::Extrema) => Some(O::Difference),
            (Self::Threshold(k), O::Extrema | O::Difference) => Some(O::SpreadFlag(k)),
            (Self::Bucket(width), O::Extrema | O::Difference) if width > 0 => {
                Some(O::SpreadBucket(width))
            }
            (Self::Not, O::SpreadFlag(k)) => Some(O::WithinRange(k)),
            (Self::Not, O::WithinRange(k)) => Some(O::SpreadFlag(k)),
            (Self::And { at_least, below }, O::Extrema | O::Difference) if at_least < below => {
                Some(O::SpreadBand { at_least, below })
            }
            (Self::Pair(a, b), O::Extrema) => Some(O::Pair(a, b)),
            (Self::First, O::Pair(a, _)) | (Self::Second, O::Pair(_, a)) => Some(a.observation()),
            _ => None,
        }
    }

    pub(crate) fn apply(self, parent: Observation, input: Value) -> Option<Value> {
        let output = self.output(parent)?;
        if !input.matches(parent) {
            return None;
        }
        self.apply_admitted(output, input)
    }

    // A graph node stores the result of output(parent) at construction.
    // Its operands come from that same immutable graph. Keep value-shape
    // and arithmetic checks here without re-deriving the type per batch.
    #[inline]
    pub(crate) fn apply_admitted(self, output: Observation, input: Value) -> Option<Value> {
        match (self, input) {
            (Self::Identity, v) => Some(v),
            (Self::Min, Value::Extrema(lo, _)) => Some(Value::Weight(lo)),
            (Self::Max, Value::Extrema(_, hi)) => Some(Value::Weight(hi)),
            (Self::Diff, v) => Some(Value::Difference(v.spread()?)),
            (Self::Threshold(k), v) => Some(Value::Flag(v.spread()? >= k)),
            (Self::Bucket(width), v) => Some(Value::Bucket(v.spread()?.checked_div(width)?)),
            (Self::Not, Value::Flag(flag)) => Some(Value::Flag(!flag)),
            (Self::And { at_least, below }, v) => {
                let d = v.spread()?;
                Some(Value::Flag((d >= at_least) & (d < below)))
            }
            (Self::Pair(a, b), Value::Extrema(lo, hi)) => {
                Some(Value::Pair(a.read(lo, hi), b.read(lo, hi)))
            }
            (Self::First, Value::Pair(v, _)) | (Self::Second, Value::Pair(_, v)) => match output {
                Observation::Difference => Some(Value::Difference(v)),
                Observation::MinWeight | Observation::MaxWeight => Some(Value::Weight(v)),
                _ => None,
            },
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Observation as O, Projection as P, Scalar, Value as V};

    #[test]
    fn direct_and_factored_observations_agree_on_every_u16_gap() {
        for gap in 0..=u16::MAX {
            let endpoints = V::Extrema(u16::MAX - gap, u16::MAX);
            let difference = P::Diff.apply(O::Extrema, endpoints).unwrap();
            assert_eq!(difference, V::Difference(gap));
            for (projection, expected) in [
                (P::Threshold(0), V::Flag(true)),
                (P::Threshold(10), V::Flag(gap >= 10)),
                (P::Threshold(u16::MAX), V::Flag(gap == u16::MAX)),
                (P::Bucket(10), V::Bucket(gap / 10)),
                (
                    P::And {
                        at_least: 10,
                        below: 100,
                    },
                    V::Flag((10..100).contains(&gap)),
                ),
            ] {
                assert_eq!(projection.apply(O::Extrema, endpoints), Some(expected));
                assert_eq!(projection.apply(O::Difference, difference), Some(expected));
            }
            let flag = P::Threshold(10).apply(O::Extrema, endpoints).unwrap();
            let within = P::Not.apply(O::SpreadFlag(10), flag).unwrap();
            assert_eq!(within, V::Flag(gap < 10));
            assert_eq!(P::Not.apply(O::WithinRange(10), within), Some(flag));
        }
    }

    #[test]
    fn extracting_either_component_preserves_its_meaning() {
        let input = V::Extrema(42, 65);
        let choices = [
            (Scalar::Min, P::Min, O::MinWeight, V::Weight(42)),
            (Scalar::Max, P::Max, O::MaxWeight, V::Weight(65)),
            (Scalar::Diff, P::Diff, O::Difference, V::Difference(23)),
        ];
        for left in choices {
            for right in choices {
                let pair = P::Pair(left.0, right.0);
                let ty = pair.output(O::Extrema).unwrap();
                let value = pair.apply(O::Extrema, input).unwrap();
                for (pick, (_, direct, obs, expected)) in [(P::First, left), (P::Second, right)] {
                    assert_eq!(pick.output(ty), Some(obs));
                    assert_eq!(pick.apply(ty, value), Some(expected));
                    assert_eq!(direct.apply(O::Extrema, input), Some(expected));
                }
            }
        }
    }

    #[test]
    fn invalid_parameters_and_wrong_parent_types_fail_closed() {
        for (projection, parent) in [
            (P::Bucket(0), O::Extrema),
            (P::Identity, O::SpreadBucket(0)),
            (
                P::And {
                    at_least: 2,
                    below: 2,
                },
                O::Difference,
            ),
            (
                P::And {
                    at_least: 3,
                    below: 2,
                },
                O::Extrema,
            ),
            (
                P::Identity,
                O::SpreadBand {
                    at_least: 2,
                    below: 1,
                },
            ),
            (P::Threshold(100), O::SpreadFlag(10)),
            (P::Threshold(10), O::MinWeight),
            (
                P::Not,
                O::SpreadBand {
                    at_least: 10,
                    below: 20,
                },
            ),
            (P::Pair(Scalar::Min, Scalar::Max), O::Difference),
            (P::First, O::Extrema),
        ] {
            assert_eq!(projection.output(parent), None);
        }
        assert_eq!(P::Not.output(O::SpreadFlag(10)), Some(O::WithinRange(10)));
        assert_eq!(P::Not.output(O::WithinRange(10)), Some(O::SpreadFlag(10)));
        assert_eq!(P::Identity.apply(O::Extrema, V::Extrema(8, 3)), None);
        assert_eq!(P::Threshold(4).apply(O::Difference, V::Extrema(3, 8)), None);
        assert_eq!(P::Identity.apply(O::MinWeight, V::Difference(5)), None);
    }
}
