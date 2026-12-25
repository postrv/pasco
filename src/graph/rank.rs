//! Fixed-access rank kernels. The reference charge is always the cost of
//! sixteen bit decisions, independent of ties and of the backend's lowering.

use crate::memory::{Arena, clear};
use crate::proof::{MAX_WIDTH, RunError};

const SORT_WIDTH: usize = 64;
const SPLIT_SELECT_MIN: usize = 65;

// Public shape only. Preserved for Wasm codegen parity.
pub(crate) fn use_network(width: usize, interior_ranks: usize) -> bool {
    width <= SORT_WIDTH && (interior_ranks >= 2 || (interior_ranks == 1 && width <= 32))
}

// Native SIMD sorting networks beat 16-pass binary search for any interior
// rank up to 64 wires. Depends solely on public graph shape and width.
#[inline]
pub(super) fn use_native_network(width: usize, interior_ranks: usize) -> bool {
    width <= SORT_WIDTH && interior_ranks >= 1
}

pub(crate) fn interior(width: usize, rank: u16) -> bool {
    rank != 0 && usize::from(rank) + 1 < width
}

// Batcher's odd-even mergesort layer schedule shared with the Wasm emitter.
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

#[inline(always)]
fn cs(a: u16, b: u16) -> (u16, u16) {
    (a.min(b), a.max(b))
}

#[inline(always)]
pub(super) fn sort4([a, b, c, d]: [u16; 4]) -> [u16; 4] {
    let (a, b) = cs(a, b);
    let (c, d) = cs(c, d);
    let (a, c) = cs(a, c);
    let (b, d) = cs(b, d);
    let (b, c) = cs(b, c);
    [a, b, c, d]
}

// Optimal 19-comparator, depth-6 sorting network for 8 wires.
#[inline(always)]
pub(super) fn sort8([a, b, c, d, e, f, g, h]: [u16; 8]) -> [u16; 8] {
    let (a, c) = cs(a, c);
    let (b, d) = cs(b, d);
    let (e, g) = cs(e, g);
    let (f, h) = cs(f, h);

    let (a, e) = cs(a, e);
    let (b, f) = cs(b, f);
    let (c, g) = cs(c, g);
    let (d, h) = cs(d, h);

    let (a, b) = cs(a, b);
    let (c, d) = cs(c, d);
    let (e, f) = cs(e, f);
    let (g, h) = cs(g, h);

    let (c, e) = cs(c, e);
    let (d, f) = cs(d, f);

    let (b, e) = cs(b, e);
    let (d, g) = cs(d, g);

    let (b, c) = cs(b, c);
    let (d, e) = cs(d, e);
    let (f, g) = cs(f, g);

    [a, b, c, d, e, f, g, h]
}

// Optimal 60-comparator, depth-9 sorting network for 16 wires (Green / Knuth
// TAOCP Vol. 3 Fig. 49).
#[inline(always)]
fn sort16_wires(w: [u16; 16]) -> [u16; 16] {
    let [
        w0,
        w1,
        w2,
        w3,
        w4,
        w5,
        w6,
        w7,
        w8,
        w9,
        w10,
        w11,
        w12,
        w13,
        w14,
        w15,
    ] = w;
    let (w0, w1) = cs(w0, w1);
    let (w2, w3) = cs(w2, w3);
    let (w4, w5) = cs(w4, w5);
    let (w6, w7) = cs(w6, w7);
    let (w8, w9) = cs(w8, w9);
    let (w10, w11) = cs(w10, w11);
    let (w12, w13) = cs(w12, w13);
    let (w14, w15) = cs(w14, w15);

    let (w0, w2) = cs(w0, w2);
    let (w1, w3) = cs(w1, w3);
    let (w4, w6) = cs(w4, w6);
    let (w5, w7) = cs(w5, w7);
    let (w8, w10) = cs(w8, w10);
    let (w9, w11) = cs(w9, w11);
    let (w12, w14) = cs(w12, w14);
    let (w13, w15) = cs(w13, w15);

    let (w0, w4) = cs(w0, w4);
    let (w1, w5) = cs(w1, w5);
    let (w2, w6) = cs(w2, w6);
    let (w3, w7) = cs(w3, w7);
    let (w8, w12) = cs(w8, w12);
    let (w9, w13) = cs(w9, w13);
    let (w10, w14) = cs(w10, w14);
    let (w11, w15) = cs(w11, w15);

    let (w0, w8) = cs(w0, w8);
    let (w1, w9) = cs(w1, w9);
    let (w2, w10) = cs(w2, w10);
    let (w3, w11) = cs(w3, w11);
    let (w4, w12) = cs(w4, w12);
    let (w5, w13) = cs(w5, w13);
    let (w6, w14) = cs(w6, w14);
    let (w7, w15) = cs(w7, w15);

    let (w5, w10) = cs(w5, w10);
    let (w6, w9) = cs(w6, w9);
    let (w3, w12) = cs(w3, w12);
    let (w13, w14) = cs(w13, w14);
    let (w7, w11) = cs(w7, w11);
    let (w1, w2) = cs(w1, w2);
    let (w4, w8) = cs(w4, w8);

    let (w1, w4) = cs(w1, w4);
    let (w7, w13) = cs(w7, w13);
    let (w2, w8) = cs(w2, w8);
    let (w11, w14) = cs(w11, w14);

    let (w2, w4) = cs(w2, w4);
    let (w5, w6) = cs(w5, w6);
    let (w9, w10) = cs(w9, w10);
    let (w11, w13) = cs(w11, w13);
    let (w3, w8) = cs(w3, w8);
    let (w7, w12) = cs(w7, w12);

    let (w6, w8) = cs(w6, w8);
    let (w10, w12) = cs(w10, w12);
    let (w3, w5) = cs(w3, w5);
    let (w7, w9) = cs(w7, w9);

    let (w3, w4) = cs(w3, w4);
    let (w5, w6) = cs(w5, w6);
    let (w7, w8) = cs(w7, w8);
    let (w9, w10) = cs(w9, w10);
    let (w11, w12) = cs(w11, w12);

    let (w6, w7) = cs(w6, w7);
    let (w8, w9) = cs(w8, w9);

    [
        w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
    ]
}

// 32-comparator depth-4 bitonic merge on a 16-wire bitonic sequence.
#[inline(always)]
fn bitonic16_wires(w: [u16; 16]) -> [u16; 16] {
    let [
        w0,
        w1,
        w2,
        w3,
        w4,
        w5,
        w6,
        w7,
        w8,
        w9,
        w10,
        w11,
        w12,
        w13,
        w14,
        w15,
    ] = w;
    let (w0, w8) = cs(w0, w8);
    let (w1, w9) = cs(w1, w9);
    let (w2, w10) = cs(w2, w10);
    let (w3, w11) = cs(w3, w11);
    let (w4, w12) = cs(w4, w12);
    let (w5, w13) = cs(w5, w13);
    let (w6, w14) = cs(w6, w14);
    let (w7, w15) = cs(w7, w15);

    let (w0, w4) = cs(w0, w4);
    let (w1, w5) = cs(w1, w5);
    let (w2, w6) = cs(w2, w6);
    let (w3, w7) = cs(w3, w7);
    let (w8, w12) = cs(w8, w12);
    let (w9, w13) = cs(w9, w13);
    let (w10, w14) = cs(w10, w14);
    let (w11, w15) = cs(w11, w15);

    let (w0, w2) = cs(w0, w2);
    let (w1, w3) = cs(w1, w3);
    let (w4, w6) = cs(w4, w6);
    let (w5, w7) = cs(w5, w7);
    let (w8, w10) = cs(w8, w10);
    let (w9, w11) = cs(w9, w11);
    let (w12, w14) = cs(w12, w14);
    let (w13, w15) = cs(w13, w15);

    let (w0, w1) = cs(w0, w1);
    let (w2, w3) = cs(w2, w3);
    let (w4, w5) = cs(w4, w5);
    let (w6, w7) = cs(w6, w7);
    let (w8, w9) = cs(w8, w9);
    let (w10, w11) = cs(w10, w11);
    let (w12, w13) = cs(w12, w13);
    let (w14, w15) = cs(w14, w15);

    [
        w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
    ]
}

// Passing 8-element slices makes LLVM's loop vectorizer enter the 8-wide
// ld4.8h + 120 umin.8h/umax.8h + st4.8h loop, sorting all 4 runs of 16 in one pass.
#[inline(never)]
fn sort16_soa_8(
    a0: &mut [[u16; 4]],
    a1: &mut [[u16; 4]],
    b0: &mut [[u16; 4]],
    b1: &mut [[u16; 4]],
) {
    for (((x0, x1), y0), y1) in a0
        .iter_mut()
        .zip(a1.iter_mut())
        .zip(b0.iter_mut())
        .zip(b1.iter_mut())
    {
        let [w0, w1, w2, w3] = *x0;
        let [w4, w5, w6, w7] = *x1;
        let [w8, w9, w10, w11] = *y0;
        let [w12, w13, w14, w15] = *y1;
        let [
            w0,
            w1,
            w2,
            w3,
            w4,
            w5,
            w6,
            w7,
            w8,
            w9,
            w10,
            w11,
            w12,
            w13,
            w14,
            w15,
        ] = sort16_wires([
            w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
        ]);
        *x0 = [w0, w1, w2, w3];
        *x1 = [w4, w5, w6, w7];
        *y0 = [w8, w9, w10, w11];
        *y1 = [w12, w13, w14, w15];
    }
}

// 8-wide ld4.8h + 64 umin.8h/umax.8h + st4.8h bitonic16 finish across 4 runs.
#[inline(never)]
fn bitonic16_soa_8(
    a0: &mut [[u16; 4]],
    a1: &mut [[u16; 4]],
    b0: &mut [[u16; 4]],
    b1: &mut [[u16; 4]],
) {
    for (((x0, x1), y0), y1) in a0
        .iter_mut()
        .zip(a1.iter_mut())
        .zip(b0.iter_mut())
        .zip(b1.iter_mut())
    {
        let [w0, w1, w2, w3] = *x0;
        let [w4, w5, w6, w7] = *x1;
        let [w8, w9, w10, w11] = *y0;
        let [w12, w13, w14, w15] = *y1;
        let [
            w0,
            w1,
            w2,
            w3,
            w4,
            w5,
            w6,
            w7,
            w8,
            w9,
            w10,
            w11,
            w12,
            w13,
            w14,
            w15,
        ] = bitonic16_wires([
            w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
        ]);
        *x0 = [w0, w1, w2, w3];
        *x1 = [w4, w5, w6, w7];
        *y0 = [w8, w9, w10, w11];
        *y1 = [w12, w13, w14, w15];
    }
}

// Pure NEON rev64.8h + umin.8h/umax.8h across 8 quad pairs (0 scalar ops).
#[inline(never)]
fn cs_quads_rev_8(a: &mut [[u16; 4]; 8], b: &mut [[u16; 4]; 8]) {
    for (x, y) in a.iter_mut().zip(b.iter_mut()) {
        for (p, q) in x.iter_mut().zip(y.iter_mut().rev()) {
            let (mn, mx) = ((*p).min(*q), (*p).max(*q));
            *p = mn;
            *q = mx;
        }
    }
}

// Slots [0, 1, 2, 3] hold [run0, run2, run1, run3].
// Compares [run0, run2] against rev([run1, run3]) in 4 contiguous 8-u16 NEON ops.
#[inline(never)]
fn merge32_cross_4x4(
    a0: &mut [[u16; 4]; 4],
    a1: &mut [[u16; 4]; 4],
    b0: &mut [[u16; 4]; 4],
    b1: &mut [[u16; 4]; 4],
) {
    #[inline(always)]
    fn rev2(x: &mut [[u16; 4]; 2], y: &mut [[u16; 4]; 2]) {
        for (p, q) in x.iter_mut().zip(y.iter_mut()) {
            for (u, v) in p.iter_mut().zip(q.iter_mut().rev()) {
                let (mn, mx) = ((*u).min(*v), (*u).max(*v));
                *u = mn;
                *v = mx;
            }
        }
    }
    let ([a0_lo, a0_hi], _) = a0.as_chunks_mut::<2>() else {
        return;
    };
    let ([a1_lo, a1_hi], _) = a1.as_chunks_mut::<2>() else {
        return;
    };
    let ([b0_lo, b0_hi], _) = b0.as_chunks_mut::<2>() else {
        return;
    };
    let ([b1_lo, b1_hi], _) = b1.as_chunks_mut::<2>() else {
        return;
    };
    rev2(a0_lo, b1_hi);
    rev2(a1_lo, b0_hi);
    rev2(b0_lo, a1_hi);
    rev2(b1_lo, a0_hi);
}

// Forward stride-16 layer on [run0, run2, run1, run3]: compares [0..2] vs [2..4]
// in 4 contiguous 8-u16 NEON umin.8h/umax.8h ops.
#[inline(never)]
fn merge64_s16_4x4(
    a0: &mut [[u16; 4]; 4],
    a1: &mut [[u16; 4]; 4],
    b0: &mut [[u16; 4]; 4],
    b1: &mut [[u16; 4]; 4],
) {
    #[inline(always)]
    fn fwd2(x: &mut [[u16; 4]; 2], y: &mut [[u16; 4]; 2]) {
        for (u, v) in x
            .as_flattened_mut()
            .iter_mut()
            .zip(y.as_flattened_mut().iter_mut())
        {
            let (mn, mx) = ((*u).min(*v), (*u).max(*v));
            *u = mn;
            *v = mx;
        }
    }
    let ([a0_lo, a0_hi], _) = a0.as_chunks_mut::<2>() else {
        return;
    };
    let ([a1_lo, a1_hi], _) = a1.as_chunks_mut::<2>() else {
        return;
    };
    let ([b0_lo, b0_hi], _) = b0.as_chunks_mut::<2>() else {
        return;
    };
    let ([b1_lo, b1_hi], _) = b1.as_chunks_mut::<2>() else {
        return;
    };
    fwd2(a0_lo, a0_hi);
    fwd2(a1_lo, a1_hi);
    fwd2(b0_lo, b0_hi);
    fwd2(b1_lo, b1_hi);
}

// RAII stack scratch for the 4x16 SIMD sorting network; clears all active
// secret lanes on drop so no unsorted copies persist on the stack.
struct Sort4x4Scratch {
    a0: [[u16; 4]; 8],
    a1: [[u16; 4]; 8],
    b0: [[u16; 4]; 8],
    b1: [[u16; 4]; 8],
}

impl Drop for Sort4x4Scratch {
    fn drop(&mut self) {
        if let Some(s) = self.a0.get_mut(..4) {
            clear(s.as_flattened_mut());
        }
        if let Some(s) = self.a1.get_mut(..4) {
            clear(s.as_flattened_mut());
        }
        if let Some(s) = self.b0.get_mut(..4) {
            clear(s.as_flattened_mut());
        }
        if let Some(s) = self.b1.get_mut(..4) {
            clear(s.as_flattened_mut());
        }
    }
}

fn sort32_in_place(dst: &mut [u16; 32]) {
    let ([c0, c1, c2, c3, c4, c5, c6, c7], _) = dst.as_chunks::<4>() else {
        return;
    };
    let z = [0u16; 4];
    let mut s = Sort4x4Scratch {
        a0: [*c0, z, *c4, z, z, z, z, z],
        a1: [*c1, z, *c5, z, z, z, z, z],
        b0: [*c2, z, *c6, z, z, z, z, z],
        b1: [*c3, z, *c7, z, z, z, z, z],
    };
    sort16_soa_8(&mut s.a0[..], &mut s.a1[..], &mut s.b0[..], &mut s.b1[..]);
    if let (Some(a0), Some(a1), Some(b0), Some(b1)) = (
        s.a0.first_chunk_mut::<4>(),
        s.a1.first_chunk_mut::<4>(),
        s.b0.first_chunk_mut::<4>(),
        s.b1.first_chunk_mut::<4>(),
    ) {
        merge32_cross_4x4(a0, a1, b0, b1);
    }
    bitonic16_soa_8(&mut s.a0[..], &mut s.a1[..], &mut s.b0[..], &mut s.b1[..]);
    let [r0_a0, _, r1_a0, ..] = s.a0;
    let [r0_a1, _, r1_a1, ..] = s.a1;
    let [r0_b0, _, r1_b0, ..] = s.b0;
    let [r0_b1, _, r1_b1, ..] = s.b1;
    if let ([o0, o1, o2, o3, o4, o5, o6, o7], _) = dst.as_chunks_mut::<4>() {
        *o0 = r0_a0;
        *o1 = r0_a1;
        *o2 = r0_b0;
        *o3 = r0_b1;
        *o4 = r1_a0;
        *o5 = r1_a1;
        *o6 = r1_b0;
        *o7 = r1_b1;
    }
}

fn sort64_into_slice(input: &[u16; SORT_WIDTH], out: &mut [u16; SORT_WIDTH]) {
    let (
        [
            c0,
            c1,
            c2,
            c3,
            c4,
            c5,
            c6,
            c7,
            c8,
            c9,
            c10,
            c11,
            c12,
            c13,
            c14,
            c15,
        ],
        _,
    ) = input.as_chunks::<4>()
    else {
        return;
    };
    let z = [0u16; 4];
    // Slot order [run0, run2, run1, run3] aligns merge32_cross and merge64_s16
    // to contiguous 128-bit NEON halves.
    let mut s = Sort4x4Scratch {
        a0: [*c0, *c8, *c4, *c12, z, z, z, z],
        a1: [*c1, *c9, *c5, *c13, z, z, z, z],
        b0: [*c2, *c10, *c6, *c14, z, z, z, z],
        b1: [*c3, *c11, *c7, *c15, z, z, z, z],
    };

    sort16_soa_8(&mut s.a0[..], &mut s.a1[..], &mut s.b0[..], &mut s.b1[..]);

    if let (Some(a0), Some(a1), Some(b0), Some(b1)) = (
        s.a0.first_chunk_mut::<4>(),
        s.a1.first_chunk_mut::<4>(),
        s.b0.first_chunk_mut::<4>(),
        s.b1.first_chunk_mut::<4>(),
    ) {
        merge32_cross_4x4(a0, a1, b0, b1);
    }
    bitonic16_soa_8(&mut s.a0[..], &mut s.a1[..], &mut s.b0[..], &mut s.b1[..]);

    // Merge 32+32 reversed layer: compare (run0=0, rev(run3=3)) and
    // (run1=2, rev(run2=1)) using a single 8-quad pure NEON rev64+umin/umax pass.
    let [a0_0, a0_1, a0_2, a0_3, ..] = s.a0;
    let [a1_0, a1_1, a1_2, a1_3, ..] = s.a1;
    let [b0_0, b0_1, b0_2, b0_3, ..] = s.b0;
    let [b1_0, b1_1, b1_2, b1_3, ..] = s.b1;
    let mut x = [a0_0, a0_2, a1_0, a1_2, b0_0, b0_2, b1_0, b1_2];
    let mut y = [b1_3, b1_1, b0_3, b0_1, a1_3, a1_1, a0_3, a0_1];
    cs_quads_rev_8(&mut x, &mut y);
    let [x0, x1, x2, x3, x4, x5, x6, x7] = x;
    let [y0, y1, y2, y3, y4, y5, y6, y7] = y;
    s.a0 = [x0, y7, x1, y6, z, z, z, z];
    s.a1 = [x2, y5, x3, y4, z, z, z, z];
    s.b0 = [x4, y3, x5, y2, z, z, z, z];
    s.b1 = [x6, y1, x7, y0, z, z, z, z];
    clear(x.as_flattened_mut());
    clear(y.as_flattened_mut());

    if let (Some(a0), Some(a1), Some(b0), Some(b1)) = (
        s.a0.first_chunk_mut::<4>(),
        s.a1.first_chunk_mut::<4>(),
        s.b0.first_chunk_mut::<4>(),
        s.b1.first_chunk_mut::<4>(),
    ) {
        merge64_s16_4x4(a0, a1, b0, b1);
    }
    bitonic16_soa_8(&mut s.a0[..], &mut s.a1[..], &mut s.b0[..], &mut s.b1[..]);

    let [r0_a0, r2_a0, r1_a0, r3_a0, ..] = s.a0;
    let [r0_a1, r2_a1, r1_a1, r3_a1, ..] = s.a1;
    let [r0_b0, r2_b0, r1_b0, r3_b0, ..] = s.b0;
    let [r0_b1, r2_b1, r1_b1, r3_b1, ..] = s.b1;
    if let (
        [
            o0,
            o1,
            o2,
            o3,
            o4,
            o5,
            o6,
            o7,
            o8,
            o9,
            o10,
            o11,
            o12,
            o13,
            o14,
            o15,
        ],
        _,
    ) = out.as_chunks_mut::<4>()
    {
        *o0 = r0_a0;
        *o1 = r0_a1;
        *o2 = r0_b0;
        *o3 = r0_b1;
        *o4 = r1_a0;
        *o5 = r1_a1;
        *o6 = r1_b0;
        *o7 = r1_b1;
        *o8 = r2_a0;
        *o9 = r2_a1;
        *o10 = r2_b0;
        *o11 = r2_b1;
        *o12 = r3_a0;
        *o13 = r3_a1;
        *o14 = r3_b0;
        *o15 = r3_b1;
    }
}

// Sort directly into a caller-provided 64-slot buffer in place with zero
// intermediate copies. Caller owns clearing if not returning the buffer.
pub(super) fn sort_into(input: &[u16], dst: &mut [u16; SORT_WIDTH]) -> Result<usize, RunError> {
    let n = input.len();
    if n > SORT_WIDTH {
        return Err(RunError::InvalidProgram);
    }
    if let Some(full) = input.first_chunk::<SORT_WIDTH>() {
        sort64_into_slice(full, dst);
        return Ok(64);
    }
    if let Some(prefix) = dst.get_mut(..n) {
        prefix.copy_from_slice(input);
    }
    match n {
        0..=4 => {
            if let Some(chunk) = dst.first_chunk_mut::<4>() {
                *chunk = sort4(*chunk);
            }
            Ok(4)
        }
        5..=8 => {
            if let Some(chunk) = dst.first_chunk_mut::<8>() {
                *chunk = sort8(*chunk);
            }
            Ok(8)
        }
        9..=16 => {
            if let Some(chunk) = dst.first_chunk_mut::<16>() {
                *chunk = sort16_wires(*chunk);
            }
            Ok(16)
        }
        17..=32 => {
            if let Some(chunk) = dst.first_chunk_mut::<32>() {
                sort32_in_place(chunk);
            }
            Ok(32)
        }
        _ => {
            let mut copy = *dst;
            sort64_into_slice(&copy, dst);
            clear(&mut copy);
            Ok(64)
        }
    }
}

#[inline(always)]
pub(super) fn sort64_full(input: &[u16; SORT_WIDTH]) -> [u16; SORT_WIDTH] {
    let mut out = [0u16; SORT_WIDTH];
    sort64_into_slice(input, &mut out);
    out
}

pub(super) struct Sorted {
    values: [u16; SORT_WIDTH],
    active: usize,
}

impl Sorted {
    // The graph has already reserved every rank's full allowance. Keep a
    // single sorted copy for this invocation only, clearing active lanes on drop.
    pub(super) fn new(input: &[u16]) -> Result<Self, RunError> {
        if let Some(full) = input.first_chunk::<SORT_WIDTH>() {
            return Ok(Self {
                values: sort64_full(full),
                active: SORT_WIDTH,
            });
        }
        let mut sorted = Self {
            values: [u16::MAX; SORT_WIDTH],
            active: 0,
        };
        sorted.active = sort_into(input, &mut sorted.values)?;
        Ok(sorted)
    }

    #[inline(always)]
    pub(super) fn get(&self, rank: u16) -> Result<u16, RunError> {
        self.values
            .get(usize::from(rank))
            .copied()
            .ok_or(RunError::InvalidProgram)
    }

    #[inline(always)]
    pub(super) fn as_slice(&self, width: usize) -> &[u16] {
        self.values.get(..width).unwrap_or(&[])
    }
}

impl Drop for Sorted {
    fn drop(&mut self) {
        if let Some(active) = self.values.get_mut(..self.active) {
            clear(active);
        }
    }
}

// RAII stack byte buffer used only when no host Arena is provided.
struct ByteScratch {
    buf: [u8; MAX_WIDTH],
    len: usize,
}

impl Drop for ByteScratch {
    fn drop(&mut self) {
        if let Some(active) = self.buf.get_mut(..self.len) {
            clear(active);
        }
    }
}

// Count bytes strictly below `threshold` in 4-way unrolled 16-lane u8 SIMD.
// Accumulating into a 64-byte array (4 NEON regs) guarantees pure 13-insn
// `ldp` + `cmhi.16b` + `sub.16b` loops AND fully in-register horizontal sum
// with zero stack spills (`len <= MAX_WIDTH (4096)` bounds lanes <= 64 <= 255).
#[inline]
fn count_below_u8(bytes: &[u8], threshold: u8) -> u16 {
    let mut acc = [0u8; 64];
    let (blocks, rem) = bytes.as_chunks::<64>();
    for block in blocks {
        for (a, &x) in acc.iter_mut().zip(block) {
            *a = a.wrapping_add(u8::from(x < threshold));
        }
    }
    let mut total: u16 = 0;
    for a in acc {
        total = total.wrapping_add(u16::from(a));
    }
    for &x in rem {
        total = total.wrapping_add(u16::from(x < threshold));
    }
    total
}

// Two-stage oblivious byte-split selection over a caller-owned cleared byte
// buffer: resolves the high byte in 7 u8x16 passes (fusing bit 15 into
// packing), then resolves the low byte in 7 u8x16 passes (fusing bit 7 into
// masking). Zero data-dependent branches or indices.
fn select_wide_u8_in(input: &[u16], bytes: &mut [u8], rank: u16) -> Result<u16, RunError> {
    // Stage 1: pack high bytes (uzp2.16b) and fuse bit 15 (< 0x80) in 64-byte
    // u8 SIMD blocks. Counting against `dst` right after packing guarantees
    // LLVM uses `cmge.16b` on packed u8 vectors with zero stack spills.
    let mut acc15 = [0u8; 64];
    let (in_blocks, in_rem) = input.as_chunks::<64>();
    let (dst_blocks, dst_rem) = bytes.as_chunks_mut::<64>();
    for (src, dst) in in_blocks.iter().zip(dst_blocks) {
        for (d, &x) in dst.iter_mut().zip(src) {
            *d = (x >> 8) as u8;
        }
        for (a, &hi) in acc15.iter_mut().zip(dst.iter()) {
            *a = a.wrapping_add(u8::from(hi < 0x80));
        }
    }
    let mut c15: u16 = 0;
    for a in acc15 {
        c15 = c15.wrapping_add(u16::from(a));
    }
    for (d, &x) in dst_rem.iter_mut().zip(in_rem) {
        let hi = (x >> 8) as u8;
        *d = hi;
        c15 = c15.wrapping_add(u16::from(hi < 0x80));
    }
    let take15 = u16::from(c15 <= rank);
    let mask15 = 0u16.wrapping_sub(take15);
    let mut hi_ans: u8 = (take15 as u8) << 7;
    let mut below_hi: u16 = c15 & mask15;

    for bit in (0..7u32).rev() {
        let cand = hi_ans | (1u8 << bit);
        let c = count_below_u8(bytes, cand);
        let mask = 0u16.wrapping_sub(u16::from(c <= rank));
        hi_ans |= (1u8 << bit) & (mask as u8);
        below_hi = (c & mask) | (below_hi & !mask);
    }

    let rem_rank = rank.wrapping_sub(below_hi);

    // Stage 2: mask low bytes (0xFF whenever high byte != hi_ans; since every
    // binary-search candidate is <= 0xFF, 0xFF < cand is always false) and
    // fuse bit 7 (< 0x80) in 64-byte u8 SIMD blocks without widening or spills.
    let mut acc7 = [0u8; 64];
    let (dst_blocks, dst_rem) = bytes.as_chunks_mut::<64>();
    for (src, dst) in in_blocks.iter().zip(dst_blocks) {
        for ((d, a), &x) in dst.iter_mut().zip(&mut acc7).zip(src) {
            let neq = u8::from(((x >> 8) as u8) != hi_ans);
            let masked = (x as u8) | 0u8.wrapping_sub(neq);
            *d = masked;
            *a = a.wrapping_add(u8::from(masked < 0x80));
        }
    }
    let mut c7: u16 = 0;
    for a in acc7 {
        c7 = c7.wrapping_add(u16::from(a));
    }
    for (d, &x) in dst_rem.iter_mut().zip(in_rem) {
        let neq = u8::from(((x >> 8) as u8) != hi_ans);
        let masked = (x as u8) | 0u8.wrapping_sub(neq);
        *d = masked;
        c7 = c7.wrapping_add(u16::from(masked < 0x80));
    }
    let mut lo_ans: u8 = u8::from(c7 <= rem_rank) << 7;

    for bit in (0..7u32).rev() {
        let cand = lo_ans | (1u8 << bit);
        let c = count_below_u8(bytes, cand);
        let mask = 0u8.wrapping_sub(u8::from(c <= rem_rank));
        lo_ans |= (1u8 << bit) & mask;
    }

    Ok((u16::from(hi_ans) << 8) | u16::from(lo_ans))
}

fn select_wide_u8(input: &[u16], arena: Option<&mut Arena>, rank: u16) -> Result<u16, RunError> {
    let n = input.len();
    if n > MAX_WIDTH {
        return Err(RunError::InvalidProgram);
    }
    if let Some(arena) = arena {
        let mut bytes = arena.borrow_bytes(n)?;
        return select_wide_u8_in(input, &mut bytes, rank);
    }
    let mut scratch = ByteScratch {
        buf: [0u8; MAX_WIDTH],
        len: n,
    };
    let bytes = scratch.buf.get_mut(..n).ok_or(RunError::InvalidProgram)?;
    select_wide_u8_in(input, bytes, rank)
}

// For zero-based rank k, sorted[k] >= x iff at most k readings are below x.
// The scan length and access order stay fixed even for ties, all zeros and
// the largest possible weight.
pub(super) fn select(input: &[u16], rank: u16) -> Result<u16, RunError> {
    select_in(input, None, rank)
}

pub(super) fn select_in(
    input: &[u16],
    arena: Option<&mut Arena>,
    rank: u16,
) -> Result<u16, RunError> {
    if rank == 0 {
        return input.iter().copied().min().ok_or(RunError::InvalidProgram);
    }
    if usize::from(rank) + 1 == input.len() {
        return input.iter().copied().max().ok_or(RunError::InvalidProgram);
    }
    if input.len() <= SORT_WIDTH {
        return Sorted::new(input)?.get(rank);
    }
    if input.len() >= SPLIT_SELECT_MIN {
        return select_wide_u8(input, arena, rank);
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
        assert_eq!(&sorted.values[..input.len()], expected);
        assert!(sorted.values[input.len()..].iter().all(|&x| x == u16::MAX));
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

    #[test]
    fn wide_byte_split_selection_matches_reference_across_edge_distributions() {
        let mut state = 0x1234_5678u32;
        for &n in &[
            65, 66, 127, 128, 129, 255, 256, 257, 300, 511, 512, 1024, 4095, 4096,
        ] {
            let mut arena = Arena::try_new(n).unwrap();
            let distributions: Vec<Vec<u16>> = vec![
                vec![0; n],
                vec![u16::MAX; n],
                vec![0x00FF; n],
                vec![0xFF00; n],
                (0..n).map(|i| (i as u16).wrapping_mul(257)).collect(),
                (0..n).map(|i| u16::MAX - (i as u16)).collect(),
                (0..n)
                    .map(|_| {
                        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
                        (state >> 16) as u16
                    })
                    .collect(),
                // Heavy ties around 0x7FFF / 0x8000 and 0xXXFF boundaries.
                (0..n)
                    .map(|i| match i % 5 {
                        0 => 0x7FFF,
                        1 => 0x8000,
                        2 => 0x7F00,
                        3 => 0x7F80,
                        _ => 0xFFFF,
                    })
                    .collect(),
            ];
            for input in distributions {
                let mut expected = input.clone();
                expected.sort_unstable();
                for &k in &[0, 1, n / 4, n / 2, (3 * n) / 4, n - 2, n - 1] {
                    assert_eq!(
                        select(&input, k as u16),
                        Ok(expected[k]),
                        "stack mismatch at n={n}, k={k}"
                    );
                    assert_eq!(
                        select_in(&input, Some(&mut arena), k as u16),
                        Ok(expected[k]),
                        "arena mismatch at n={n}, k={k}"
                    );
                }
            }
        }
    }
}
