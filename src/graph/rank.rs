//! Fixed-access rank kernels. The reference charge is always the cost of
//! sixteen bit decisions, independent of ties and of the backend's lowering.

use crate::memory::clear;
use crate::proof::RunError;

const SORT_WIDTH: usize = 64;

// Public shape only. An isolated interior rank beyond 32 wires generally
// costs less to select than to sort a padded 64-wire block. Endpoints can
// each be reduced in a single pass if no interior ranks need sorting.
pub(crate) fn use_network(width: usize, interior_ranks: usize) -> bool {
    width <= SORT_WIDTH && (interior_ranks >= 2 || (interior_ranks == 1 && width <= 32))
}

pub(crate) fn interior(width: usize, rank: u16) -> bool {
    rank != 0 && usize::from(rank) + 1 < width
}

// Batcher's odd-even mergesort. For each block size merge its two
// sorted halves, interleaving the interior runs at decreasing strides.
// Give both backends the same layers and expose constant lengths to LLVM.
trait Network {
    fn layer<const BLOCK: usize, const STRIDE: usize>(&mut self);

    #[inline(always)]
    fn sort(&mut self, width: usize) {
        macro_rules! merge {
            ($block:literal, $($stride:literal),+) => {
                if width <= $block / 2 { return; }
                $(self.layer::<$block, $stride>();)+
            };
        }
        merge!(2, 1);
        merge!(4, 2, 1);
        merge!(8, 4, 2, 1);
        merge!(16, 8, 4, 2, 1);
        merge!(32, 16, 8, 4, 2, 1);
        merge!(64, 32, 16, 8, 4, 2, 1);
    }
}

fn offset(block: usize, stride: usize) -> usize {
    if block == 2 * stride { 0 } else { stride }
}

// Every comparison puts the minimum on the lower wire. The emitter may
// omit comparisons against virtual u16::MAX wires beyond the valid prefix.
pub(crate) fn sort_pairs(width: usize, compare: impl FnMut(usize, usize)) {
    struct Pairs<F>(usize, F);
    impl<F: FnMut(usize, usize)> Network for Pairs<F> {
        fn layer<const BLOCK: usize, const STRIDE: usize>(&mut self) {
            let start = offset(BLOCK, STRIDE);
            for base in (0..self.0).step_by(BLOCK) {
                for pair in (start..BLOCK - start).step_by(2 * STRIDE) {
                    for i in base + pair..base + pair + STRIDE {
                        if i + STRIDE < self.0 {
                            (self.1)(i, i + STRIDE);
                        }
                    }
                }
            }
        }
    }
    Pairs(width, compare).sort(width);
}

impl<const N: usize> Network for [u16; N] {
    #[inline(always)]
    fn layer<const BLOCK: usize, const STRIDE: usize>(&mut self) {
        for block in self.as_chunks_mut::<BLOCK>().0 {
            let (_, lanes) = block.split_at_mut(offset(BLOCK, STRIDE));
            for [low, high] in lanes.as_chunks_mut::<STRIDE>().0.as_chunks_mut::<2>().0 {
                for (a, b) in low.iter_mut().zip(high) {
                    (*a, *b) = ((*a).min(*b), (*a).max(*b));
                }
            }
        }
    }
}

pub(super) struct Sorted([u16; SORT_WIDTH]);

impl Sorted {
    // The graph has already reserved every rank's full allowance. Keep a
    // single sorted copy for this invocation only, including on early exits.
    pub(super) fn new(input: &[u16]) -> Result<Self, RunError> {
        let mut sorted = Self([u16::MAX; SORT_WIDTH]);
        sorted
            .0
            .get_mut(..input.len())
            .ok_or(RunError::InvalidProgram)?
            .copy_from_slice(input);
        fn block<const N: usize>(values: &mut [u16]) -> Result<(), RunError> {
            let block = values
                .first_chunk_mut::<N>()
                .ok_or(RunError::InvalidProgram)?;
            Network::sort(block, N);
            Ok(())
        }
        match input.len() {
            0..=4 => block::<4>(&mut sorted.0)?,
            5..=8 => block::<8>(&mut sorted.0)?,
            9..=16 => block::<16>(&mut sorted.0)?,
            17..=32 => block::<32>(&mut sorted.0)?,
            _ => block::<64>(&mut sorted.0)?,
        }
        Ok(sorted)
    }

    pub(super) fn get(&self, rank: u16) -> Result<u16, RunError> {
        self.0
            .get(usize::from(rank))
            .copied()
            .ok_or(RunError::InvalidProgram)
    }
}

impl Drop for Sorted {
    fn drop(&mut self) {
        clear(&mut self.0);
    }
}

// For zero-based rank k, sorted[k] >= x iff at most k readings are below x.
// Test each bit of the answer from high to low. The scan length and access
// order stay fixed even for ties, all zeros and the largest possible weight.
pub(super) fn select(input: &[u16], rank: u16) -> Result<u16, RunError> {
    if rank == 0 {
        return input.iter().copied().min().ok_or(RunError::InvalidProgram);
    }
    if usize::from(rank) + 1 == input.len() {
        return input.iter().copied().max().ok_or(RunError::InvalidProgram);
    }
    let mut result = 0;
    for bit in (0..u16::BITS).rev() {
        let candidate = result | (1u16 << bit);
        let below: u16 = input.iter().map(|&x| u16::from(x < candidate)).sum();
        let mask = 0u16.wrapping_sub(u16::from(below <= rank));
        result |= candidate & mask;
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check(input: &[u16]) {
        // Rust uses full padded blocks. Wasm skips comparisons against
        // virtual wires. Compare both with a separate standard sort.
        let mut expected = input.to_vec();
        expected.sort_unstable();
        let sorted = Sorted::new(input).unwrap();
        let mut emitted = input.to_vec();
        let mut comparisons = 0;
        sort_pairs(input.len(), |i, j| {
            assert!(i < j && j < input.len());
            comparisons += 1;
            if emitted[i] > emitted[j] {
                emitted.swap(i, j);
            }
        });
        assert!(comparisons <= super::super::rank_work(input.len()));
        assert_eq!(emitted, expected);
        assert_eq!(&sorted.0[..input.len()], expected);
        assert!(sorted.0[input.len()..].iter().all(|&x| x == u16::MAX));
    }

    #[test]
    fn zero_one_principle_through_sixteen_wires() {
        for n in 1..=16 {
            let mut input = vec![0; n];
            for bits in 0..1u32 << n {
                for (i, wire) in input.iter_mut().enumerate() {
                    *wire = ((bits >> i) & 1) as u16;
                }
                check(&input);
            }
        }
    }

    #[test]
    fn padded_networks_and_rank_scans_agree_with_reference_at_every_width() {
        let mut state = 13579u32;
        for n in 1..=SORT_WIDTH {
            for mask in [0, 1, 255, u16::MAX] {
                let input: Vec<_> = (0..n)
                    .map(|_| {
                        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
                        ((state >> 16) as u16) | mask
                    })
                    .collect();
                check(&input);
                let mut sorted = input.clone();
                sorted.sort_unstable();
                for (k, x) in sorted.into_iter().enumerate() {
                    assert_eq!(select(&input, k as u16), Ok(x));
                }
            }
        }
    }
}
