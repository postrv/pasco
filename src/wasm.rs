//! Import-free WebAssembly for the active, checked weight graph.
//!
//! An owner-side kernel receives one batch in its exported, fixed-size
//! `memory`. The immutable i32 globals `width` and `slots` count readings and
//! ordered results. Write `width` little-endian u16s at byte offset `input`
//! (0). `run() -> i32` clears that input and returns `output` (8192).
//! Each result is two little-endian u16s. Extrema and pairs use both lanes.
//! Scalars use the first, booleans are 0 or 1, and unused lanes are zero.
//! Call `clear()` to erase both buffers. All temporary wires are locals.
//! [emit] uses Wasm SIMD for five or more readings (and vectorized erasing
//! for eight or more). [emit_scalar] targets engines without SIMD using pure
//! Wasm 1.0 instructions. Both entry points use the same memory layout.
//!
//! The caller sees every result. Keep the module with the owner. It has no
//! noticeboard, release permit, input weights or imports. Fixed public loop
//! bounds and Wasm selects do not guarantee constant native execution time.

use crate::contract::{CostMode, Observation, Projection, Scalar};
use crate::graph::rank;
use crate::graph::wire::GraphNode;
use crate::logbook::Session;
use crate::proof::spread::{Step, is_tournament};
use crate::proof::wire::verify_dynamic_width;
use crate::proof::{MAX_STEPS, MAX_WIDTH, VerifyFuel};

const OUTPUT: usize = MAX_WIDTH * 2;
const BAD: &str = "Invalid checked graph for WebAssembly emission.";

// Fixed i32 scratch registers. Node results start at NODE_BASE (2 locals per
// node), followed by optional wire locals and fused-reduction outputs.
const CURSOR: usize = 0;
const READING: usize = 1;
const CANDIDATE: usize = 2;
const BELOW: usize = 3;
const TMP0: usize = 4;
const TMP1: usize = 5;
const TMP2: usize = 6;
const NODE_BASE: usize = 7;

fn lane(node: usize) -> usize {
    NODE_BASE + 2 * node
}

// Core Wasm 1.0 opcodes.
const LOOP: u8 = 0x03;
const VOID: u8 = 0x40;
const END: u8 = 0x0b;
const BR_IF: u8 = 0x0d;
const SELECT: u8 = 0x1b;
const LOCAL_GET: u8 = 0x20;
const LOCAL_SET: u8 = 0x21;
const LOCAL_TEE: u8 = 0x22;
const I64_LOAD: u8 = 0x29;
const I32_LOAD16_U: u8 = 0x2f;
const I32_STORE: u8 = 0x36;
const I64_STORE: u8 = 0x37;
const I32_STORE16: u8 = 0x3b;
const I32_CONST: u8 = 0x41;
const I64_CONST: u8 = 0x42;
const I32_EQZ: u8 = 0x45;
const I32_LT_U: u8 = 0x49;
const I32_GT_U: u8 = 0x4b;
const I32_LE_U: u8 = 0x4d;
const I32_GE_U: u8 = 0x4f;
const I32_ADD: u8 = 0x6a;
const I32_SUB: u8 = 0x6b;
const I32_DIV_U: u8 = 0x6e;
const I32_AND: u8 = 0x71;
const I32_OR: u8 = 0x72;
const I32_SHL: u8 = 0x74;
const I32_SHR_U: u8 = 0x76;
const I64_ADD: u8 = 0x7c;
const I64_SUB: u8 = 0x7d;
const I64_MUL: u8 = 0x7e;
const I64_AND: u8 = 0x83;
const I64_OR: u8 = 0x84;
const I64_XOR: u8 = 0x85;
const I64_SHR_U: u8 = 0x88;
const I32_WRAP_I64: u8 = 0xa7;
const I64_EXTEND_I32_U: u8 = 0xad;
const I32: u8 = 0x7f;
const I64: u8 = 0x7e;
const V128: u8 = 0x7b;

// Wasm fixed-width SIMD 1.0 opcodes (0xfd prefix).
const V128_LOAD: usize = 0x00;
const V128_STORE: usize = 0x0b;
const V128_CONST: usize = 0x0c;
const I8X16_SHUFFLE: usize = 0x0d;
const I8X16_SPLAT: usize = 0x0f;
const I16X8_SPLAT: usize = 0x10;
const I16X8_EXTRACT_LANE_U: usize = 0x19;
const I32X4_EXTRACT_LANE: usize = 0x1b;
const I8X16_EQ: usize = 0x23;
const I8X16_LT_U: usize = 0x26;
const I16X8_LT_U: usize = 0x30;
const I16X8_GE_U: usize = 0x36;
const V128_BITSELECT: usize = 0x52;
const V128_LOAD16_LANE: usize = 0x55;
const V128_LOAD32_LANE: usize = 0x56;
const V128_LOAD64_LANE: usize = 0x57;
const V128_LOAD64_ZERO: usize = 0x5d;
const I8X16_SUB: usize = 0x71;
const I16X8_EXTADD_PAIRWISE_I8X16_U: usize = 0x7d;
const I32X4_EXTADD_PAIRWISE_I16X8_U: usize = 0x7f;
const I16X8_ADD: usize = 0x8e;
const I16X8_ADD_SAT_U: usize = 0x90;
const I16X8_SUB: usize = 0x91;
const I16X8_MIN_U: usize = 0x97;
const I16X8_MAX_U: usize = 0x99;
const I32X4_EXTEND_LOW_I16X8_U: usize = 0xa9;
const I32X4_EXTEND_HIGH_I16X8_U: usize = 0xaa;
const I32X4_ADD: usize = 0xae;

const UNROLL: usize = 4;

// SWAR i64 masks for 4x16-bit parallel scalar operations.
const SWAR_HI15: i64 = -0x7fff_7fff_7fff_8000; // 0x8000_8000_8000_8000
const SWAR_SPLAT: i64 = 0x0001_0001_0001_0001;
const SWAR_LO16: i64 = 0x0000_ffff_0000_ffff;

// SIMD shuffle masks (16 byte lane indices).
const UZP1: [u8; 16] = [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30];
const UZP2: [u8; 16] = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31];
const SWAP_HALVES: [u8; 16] = [8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7];
const SWAP2_U16: [u8; 16] = [4, 5, 6, 7, 0, 1, 2, 3, 12, 13, 14, 15, 8, 9, 10, 11];
const SWAP1_U16: [u8; 16] = [2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13];
const REV_U16: [u8; 16] = [14, 15, 12, 13, 10, 11, 8, 9, 6, 7, 4, 5, 2, 3, 0, 1];
const BLEND4_ASC: [u8; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 24, 25, 26, 27, 28, 29, 30, 31];
const BLEND4_DESC: [u8; 16] = [16, 17, 18, 19, 20, 21, 22, 23, 8, 9, 10, 11, 12, 13, 14, 15];
const ZIP_LO16: [u8; 16] = [0, 1, 16, 17, 2, 3, 18, 19, 4, 5, 20, 21, 6, 7, 22, 23];
const ZIP_HI16: [u8; 16] = [8, 9, 24, 25, 10, 11, 26, 27, 12, 13, 28, 29, 14, 15, 30, 31];
const ZIP_LO32: [u8; 16] = [0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23];
const ZIP_HI32: [u8; 16] = [8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 28, 29, 30, 31];
const ZIP_LO64: [u8; 16] = [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23];
const ZIP_HI64: [u8; 16] = [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31];

// Bitselect masks for 8-lane in-register bitonic sorting (0xff picks min, 0x00 picks max).
const MASK_S1: [u8; 16] = [
    0xff, 0xff, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0, 0xff, 0xff,
];
const MASK_S2: [u8; 16] = [
    0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff,
];
const MASK_S3: [u8; 16] = [
    0xff, 0xff, 0, 0, 0xff, 0xff, 0, 0, 0, 0, 0xff, 0xff, 0, 0, 0xff, 0xff,
];
const MASK_M2: [u8; 16] = [
    0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff, 0, 0, 0, 0,
];
const MASK_M1: [u8; 16] = [
    0xff, 0xff, 0, 0, 0xff, 0xff, 0, 0, 0xff, 0xff, 0, 0, 0xff, 0xff, 0, 0,
];

// Optimal 19-comparator 8-wire sorting network (depth 6).
const SORT8_NET: [(usize, usize); 19] = [
    (0, 2),
    (1, 3),
    (4, 6),
    (5, 7),
    (0, 4),
    (1, 5),
    (2, 6),
    (3, 7),
    (0, 1),
    (2, 3),
    (4, 5),
    (6, 7),
    (2, 4),
    (3, 5),
    (1, 4),
    (3, 6),
    (1, 2),
    (3, 4),
    (5, 6),
];

#[derive(Clone, Copy, PartialEq, Eq)]
enum FusedOp {
    Min,
    Max,
    Sum,
    AtLeast(u16), // always k > 0 (k == 0 is constant `width`)
}

struct Code(Vec<u8>);

impl Code {
    fn op(&mut self, byte: u8) {
        self.0.push(byte);
    }

    // Unsigned LEB128 for sizes, indices and memory offsets. Nonnegative
    // i32.const operands need a further bit for the sign of the final byte.
    fn leb(&mut self, mut n: usize, signed: bool) {
        while n >= if signed { 64 } else { 128 } {
            self.op((n as u8 & 0x7f) | 0x80);
            n >>= 7;
        }
        self.op(n as u8);
    }

    fn leb_i64(&mut self, mut n: i64) {
        loop {
            let byte = (n as u8) & 0x7f;
            n >>= 7;
            let done = (n == 0 && (byte & 0x40) == 0) || (n == -1 && (byte & 0x40) != 0);
            if done {
                self.op(byte);
                break;
            }
            self.op(byte | 0x80);
        }
    }

    fn blob(&mut self, bytes: &[u8]) {
        self.leb(bytes.len(), false);
        self.0.extend_from_slice(bytes);
    }

    fn section(&mut self, id: u8, data: &[u8]) {
        self.op(id);
        self.blob(data);
    }

    fn function(i32_locals: usize, i64_locals: usize, v128_locals: usize) -> Self {
        let groups = usize::from(i32_locals > 0)
            + usize::from(i64_locals > 0)
            + usize::from(v128_locals > 0);
        let mut code = Self(vec![groups as u8]);
        for (count, ty) in [(i32_locals, I32), (i64_locals, I64), (v128_locals, V128)] {
            if count > 0 {
                code.leb(count, false);
                code.op(ty);
            }
        }
        code
    }

    fn constant(&mut self, n: usize) {
        self.op(I32_CONST);
        self.leb(n, true);
    }

    fn constant_i64(&mut self, n: i64) {
        self.op(I64_CONST);
        self.leb_i64(n);
    }

    fn get(&mut self, local: usize) {
        self.op(LOCAL_GET);
        self.leb(local, false);
    }

    fn set(&mut self, local: usize) {
        self.op(LOCAL_SET);
        self.leb(local, false);
    }

    fn tee(&mut self, local: usize) {
        self.op(LOCAL_TEE);
        self.leb(local, false);
    }

    fn memory_aligned(&mut self, op: u8, align: u8, offset: usize) {
        self.op(op);
        self.op(align);
        self.leb(offset, false);
    }

    fn load16(&mut self, offset: usize) {
        self.memory_aligned(I32_LOAD16_U, 1, offset);
    }

    fn load64(&mut self, offset: usize) {
        self.memory_aligned(I64_LOAD, 3, offset);
    }

    fn simd(&mut self, opcode: usize) {
        self.op(0xfd);
        self.leb(opcode, false);
    }

    fn v128_const(&mut self, bytes: &[u8; 16]) {
        self.simd(V128_CONST);
        self.0.extend_from_slice(bytes);
    }

    fn v128_load(&mut self, align: u8, offset: usize) {
        self.simd(V128_LOAD);
        self.op(align);
        self.leb(offset, false);
    }

    fn v128_store(&mut self, align: u8, offset: usize) {
        self.simd(V128_STORE);
        self.op(align);
        self.leb(offset, false);
    }

    fn shuffle(&mut self, lanes: &[u8; 16]) {
        self.simd(I8X16_SHUFFLE);
        self.0.extend_from_slice(lanes);
    }

    fn v128_load_lane(&mut self, op: usize, align: u8, offset: usize, lane: u8) {
        self.simd(op);
        self.op(align);
        self.leb(offset, false);
        self.op(lane);
    }

    // Iterate over complete, fixed-size chunks in `[start_byte..end_byte)`.
    // Small ranges get straight-line code. The body receives a base address
    // on the stack plus a static offset.
    fn walk_range(
        &mut self,
        start_byte: usize,
        end_byte: usize,
        stride: usize,
        unroll: usize,
        body: impl Fn(&mut Self, usize),
    ) {
        let len = end_byte.saturating_sub(start_byte);
        let mut cursor = start_byte;
        if len > 16 * stride {
            let step = unroll * stride;
            let loop_end = start_byte + len / step * step;
            self.constant(start_byte);
            self.set(CURSOR);
            self.0.extend([LOOP, VOID]);
            for pos in (0..step).step_by(stride) {
                self.get(CURSOR);
                body(self, pos);
            }
            self.get(CURSOR);
            self.constant(step);
            self.op(I32_ADD);
            self.tee(CURSOR);
            self.constant(loop_end);
            self.op(I32_LT_U);
            self.0.extend([BR_IF, 0, END]);
            cursor = loop_end;
        }
        for pos in (cursor..end_byte).step_by(stride) {
            self.constant(0);
            body(self, pos);
        }
    }

    // Clear exactly `words` u16s starting at 16-byte-aligned `offset` without
    // writing any byte beyond `offset + 2 * words`.
    fn erase(&mut self, offset: usize, words: usize, vzero: Option<usize>) {
        let mut done = 0;
        let total = words * 2;
        if let Some(vz) = vzero {
            let vec_bytes = total / 16 * 16;
            if vec_bytes > 0 {
                self.v128_const(&[0; 16]);
                self.set(vz);
                let unroll = if vec_bytes >= 512 { 8 } else { UNROLL };
                self.walk_range(0, vec_bytes, 16, unroll, |c, pos| {
                    c.get(vz);
                    c.v128_store(4, offset + pos);
                });
                done = vec_bytes;
            }
        } else {
            let qword_bytes = total / 8 * 8;
            if qword_bytes > 0 {
                let unroll = if qword_bytes >= 512 { 8 } else { UNROLL };
                self.walk_range(0, qword_bytes, 8, unroll, |c, pos| {
                    c.constant_i64(0);
                    c.memory_aligned(I64_STORE, 3, offset + pos);
                });
                done = qword_bytes;
            }
        }
        // Clear remaining 0..14 bytes in decreasing power-of-two widths.
        if total - done >= 8 {
            self.constant(0);
            self.constant_i64(0);
            self.memory_aligned(I64_STORE, 3, offset + done);
            done += 8;
        }
        if total - done >= 4 {
            self.constant(0);
            self.constant(0);
            self.memory_aligned(I32_STORE, 2, offset + done);
            done += 4;
        }
        if total - done >= 2 {
            self.constant(0);
            self.constant(0);
            self.memory_aligned(I32_STORE16, 1, offset + done);
        }
    }

    // Load `count` (0..=8) u16 readings starting at 16-byte-aligned `2 * start`,
    // padding lanes `count..8` with `fill` (0x00 or 0xff), using `tmp` only
    // when needed by lane loads. Pushes the resulting v128 onto the stack.
    fn push_vec_padded(&mut self, start: usize, count: usize, fill: u8, tmp: usize) {
        let byte_off = start * 2;
        if count == 0 {
            self.v128_const(&[fill; 16]);
            return;
        }
        if count == 8 {
            self.constant(0);
            self.v128_load(4, byte_off);
            return;
        }
        let mut loaded = 0;
        if count >= 4 && fill == 0 {
            self.constant(0);
            self.simd(V128_LOAD64_ZERO);
            self.op(3);
            self.leb(byte_off, false);
            loaded = 4;
        } else {
            self.v128_const(&[fill; 16]);
            if count >= 4 {
                self.set(tmp);
                self.constant(0);
                self.get(tmp);
                self.v128_load_lane(V128_LOAD64_LANE, 3, byte_off, 0);
                loaded = 4;
            }
        }
        if count - loaded >= 2 {
            self.set(tmp);
            self.constant(0);
            self.get(tmp);
            self.v128_load_lane(
                V128_LOAD32_LANE,
                2,
                byte_off + loaded * 2,
                (loaded / 2) as u8,
            );
            loaded += 2;
        }
        if count - loaded >= 1 {
            self.set(tmp);
            self.constant(0);
            self.get(tmp);
            self.v128_load_lane(V128_LOAD16_LANE, 1, byte_off + loaded * 2, loaded as u8);
        }
    }

    fn choose(&mut self, a: usize, b: usize, comparison: u8) {
        self.get(a);
        self.get(b);
        self.get(a);
        self.get(b);
        self.op(comparison);
        self.op(SELECT);
    }

    fn compare(&mut self, a: usize, b: usize) {
        // Both selected values stay on the stack until the last read.
        self.choose(a, b, I32_LT_U);
        self.choose(a, b, I32_GT_U);
        self.set(b);
        self.set(a);
    }

    // Horizontal sum of an i16x8 vector of non-negative counts (total <= 4096)
    // onto the stack as i32. Clobbers `tmp`.
    fn hsum_i16x8_u(&mut self, src: usize, tmp: usize) {
        self.get(src);
        self.simd(I32X4_EXTADD_PAIRWISE_I16X8_U);
        self.tee(tmp);
        self.get(tmp);
        self.get(tmp);
        self.shuffle(&SWAP_HALVES);
        self.simd(I32X4_ADD);
        self.tee(tmp);
        self.simd(I32X4_EXTRACT_LANE);
        self.op(0);
        self.get(tmp);
        self.simd(I32X4_EXTRACT_LANE);
        self.op(1);
        self.op(I32_ADD);
    }

    // Horizontal sum of 2 or 4 i8x16 accumulators (each lane <= 127) onto the
    // stack as i32. Clobbers `tmp`.
    fn hsum_i8x16_accs(&mut self, accs: &[usize], tmp: usize) {
        for (idx, &acc) in accs.iter().enumerate() {
            self.get(acc);
            self.simd(I16X8_EXTADD_PAIRWISE_I8X16_U);
            if idx > 0 {
                self.simd(I16X8_ADD);
            }
        }
        self.simd(I32X4_EXTADD_PAIRWISE_I16X8_U);
        self.tee(tmp);
        self.get(tmp);
        self.get(tmp);
        self.shuffle(&SWAP_HALVES);
        self.simd(I32X4_ADD);
        self.tee(tmp);
        self.simd(I32X4_EXTRACT_LANE);
        self.op(0);
        self.get(tmp);
        self.simd(I32X4_EXTRACT_LANE);
        self.op(1);
        self.op(I32_ADD);
    }

    // Emit a single fused SIMD reduction pass over `width >= 5` readings.
    // Writes scalar i32 results into `dst_base + i` for each op in `ops`.
    // When `fuse_erase` is true and `width >= 8`, zeroes `[0..full]` in place
    // right after each vector load and returns `full`; otherwise returns `0`.
    fn reduce_fused_simd(
        &mut self,
        width: usize,
        ops: &[FusedOp],
        dst_base: usize,
        vbase: usize,
        fuse_erase: bool,
    ) -> usize {
        if ops.is_empty() {
            return 0;
        }
        let full = width / 8 * 16;
        let tail = width % 8;

        // Small widths 5..=7 fit in one padded vector (zero loops, zero tails).
        if width < 8 {
            let v_zero = vbase;
            let v_tmp = vbase + 1;
            self.push_vec_padded(0, width, 0x00, v_tmp);
            self.set(v_zero);
            let mut pad_ones = [0u8; 16];
            for byte in pad_ones.iter_mut().skip(width * 2) {
                *byte = 0xff;
            }
            for (i, &op) in ops.iter().enumerate() {
                match op {
                    FusedOp::Min => {
                        self.get(v_zero);
                        self.v128_const(&pad_ones);
                        self.simd(0x50); // v128.or
                        self.set(v_tmp);
                        self.hreduce_u16(v_tmp, I16X8_MIN_U, dst_base + i);
                    }
                    FusedOp::Max => {
                        self.get(v_zero);
                        self.set(v_tmp);
                        self.hreduce_u16(v_tmp, I16X8_MAX_U, dst_base + i);
                    }
                    FusedOp::Sum => {
                        self.get(v_zero);
                        self.set(v_tmp);
                        self.hreduce_u16(v_tmp, I16X8_ADD_SAT_U, dst_base + i);
                    }
                    FusedOp::AtLeast(k) => {
                        self.v128_const(&[0; 16]);
                        self.get(v_zero);
                        self.constant(k.into());
                        self.simd(I16X8_SPLAT);
                        self.simd(I16X8_GE_U);
                        self.simd(I16X8_SUB);
                        self.set(v_tmp);
                        self.hsum_i16x8_u(v_tmp, v_tmp);
                        self.set(dst_base + i);
                    }
                }
            }
            return 0;
        }

        // Allocate v128 layout:
        // [0..num_k]: hoisted threshold splats
        // [num_k..num_k + ops.len()*chains]: accumulators
        // [.. + 1]: v_in
        // [.. + 2]: v_zero (used by AtLeast and fused input zeroing)
        let chains = fused_simd_chains(full, ops);
        let mut thresh_locals = Vec::with_capacity(ops.len());
        let mut next_v = vbase;
        let mut has_at_least = false;
        for &op in ops {
            if let FusedOp::AtLeast(k) = op {
                has_at_least = true;
                self.constant(k.into());
                self.simd(I16X8_SPLAT);
                self.set(next_v);
                thresh_locals.push(Some(next_v));
                next_v += 1;
            } else {
                thresh_locals.push(None);
            }
        }
        let acc_base = next_v;
        next_v += ops.len() * chains;
        let v_in = next_v;
        let v_zero = next_v + 1;
        if has_at_least || fuse_erase {
            self.v128_const(&[0; 16]);
            self.set(v_zero);
        }

        // Peel the first `chains` vectors to initialize Min/Max/Sum directly
        // without redundant splat + combine instructions.
        let need_vin_peel =
            ops.len() > 1 || fuse_erase || matches!(ops.first(), Some(FusedOp::AtLeast(_)));
        for c in 0..chains {
            self.constant(0);
            self.v128_load(4, c * 16);
            if need_vin_peel {
                self.set(v_in);
            }
            if fuse_erase {
                self.constant(0);
                self.get(v_zero);
                self.v128_store(4, c * 16);
            }
            for (i, &op) in ops.iter().enumerate() {
                let acc = acc_base + i * chains + c;
                match op {
                    FusedOp::Min | FusedOp::Max | FusedOp::Sum => {
                        if need_vin_peel {
                            self.get(v_in);
                        }
                        self.set(acc);
                    }
                    FusedOp::AtLeast(_) => {
                        if let Some(Some(vk)) = thresh_locals.get(i) {
                            self.get(v_zero);
                            self.get(v_in);
                            self.get(*vk);
                            self.simd(I16X8_GE_U);
                            self.simd(I16X8_SUB);
                            self.set(acc);
                        }
                    }
                }
            }
        }

        // Main loop over `[chains * 16 .. full)`.
        let start_byte = chains * 16;
        let unroll = if ops.len() <= 2 && full >= 512 && chains == UNROLL {
            8
        } else {
            UNROLL
        };
        let single_op = ops.len() == 1;
        self.walk_range(start_byte, full, 16, unroll, |c, pos| {
            if fuse_erase {
                c.tee(READING);
            }
            if single_op {
                if let Some(&op) = ops.first() {
                    let acc = acc_base + (pos / 16) % chains;
                    c.v128_load(4, pos);
                    if fuse_erase {
                        c.set(v_in);
                        c.get(READING);
                        c.get(v_zero);
                        c.v128_store(4, pos);
                        c.get(acc);
                        c.get(v_in);
                        match op {
                            FusedOp::Min => c.simd(I16X8_MIN_U),
                            FusedOp::Max => c.simd(I16X8_MAX_U),
                            FusedOp::Sum => c.simd(I16X8_ADD_SAT_U),
                            FusedOp::AtLeast(_) => {
                                if let Some(Some(vk)) = thresh_locals.first() {
                                    c.get(*vk);
                                    c.simd(I16X8_GE_U);
                                    c.simd(I16X8_SUB);
                                }
                            }
                        }
                        c.set(acc);
                    } else {
                        match op {
                            FusedOp::Min | FusedOp::Max | FusedOp::Sum => {
                                c.get(acc);
                                c.simd(match op {
                                    FusedOp::Min => I16X8_MIN_U,
                                    FusedOp::Max => I16X8_MAX_U,
                                    _ => I16X8_ADD_SAT_U,
                                });
                                c.set(acc);
                            }
                            FusedOp::AtLeast(_) => {
                                c.set(v_in);
                                c.get(acc);
                                c.get(v_in);
                                if let Some(Some(vk)) = thresh_locals.first() {
                                    c.get(*vk);
                                    c.simd(I16X8_GE_U);
                                    c.simd(I16X8_SUB);
                                }
                                c.set(acc);
                            }
                        }
                    }
                }
            } else {
                c.v128_load(4, pos);
                c.set(v_in);
                if fuse_erase {
                    c.get(READING);
                    c.get(v_zero);
                    c.v128_store(4, pos);
                }
                for (i, &op) in ops.iter().enumerate() {
                    let acc = acc_base + i * chains + (pos / 16) % chains;
                    c.get(acc);
                    c.get(v_in);
                    match op {
                        FusedOp::Min => c.simd(I16X8_MIN_U),
                        FusedOp::Max => c.simd(I16X8_MAX_U),
                        FusedOp::Sum => c.simd(I16X8_ADD_SAT_U),
                        FusedOp::AtLeast(_) => {
                            if let Some(Some(vk)) = thresh_locals.get(i) {
                                c.get(*vk);
                                c.simd(I16X8_GE_U);
                                c.simd(I16X8_SUB);
                            }
                        }
                    }
                    c.set(acc);
                }
            }
        });

        // Vectorized tail handling (`tail = width % 8` in `1..=7`):
        // When `fuse_erase` is active, `[0..full]` is already zeroed, so we read
        // only `[full..2*width]` via a zero-padded vector and mask lanes `tail..8`
        // to `0xffff` for Min. Otherwise Min/Max can use a single overlapping load.
        if tail > 0 {
            if fuse_erase {
                self.push_vec_padded(width - tail, tail, 0x00, v_in);
                self.set(v_in);
                let mut pad_ones = [0u8; 16];
                for byte in pad_ones.iter_mut().skip(tail * 2) {
                    *byte = 0xff;
                }
                for (i, &op) in ops.iter().enumerate() {
                    let acc = acc_base + i * chains;
                    match op {
                        FusedOp::Min => {
                            self.get(acc);
                            self.get(v_in);
                            self.v128_const(&pad_ones);
                            self.simd(0x50); // v128.or
                            self.simd(I16X8_MIN_U);
                            self.set(acc);
                        }
                        FusedOp::Max => {
                            self.get(acc);
                            self.get(v_in);
                            self.simd(I16X8_MAX_U);
                            self.set(acc);
                        }
                        FusedOp::Sum => {
                            self.get(acc);
                            self.get(v_in);
                            self.simd(I16X8_ADD_SAT_U);
                            self.set(acc);
                        }
                        FusedOp::AtLeast(_) => {
                            if let Some(Some(vk)) = thresh_locals.get(i) {
                                self.get(acc);
                                self.get(v_in);
                                self.get(*vk);
                                self.simd(I16X8_GE_U);
                                self.simd(I16X8_SUB);
                                self.set(acc);
                            }
                        }
                    }
                }
            } else {
                let needs_overlap = ops
                    .iter()
                    .any(|op| matches!(op, FusedOp::Min | FusedOp::Max));
                if needs_overlap {
                    self.constant(0);
                    self.v128_load(1, width * 2 - 16);
                    self.set(v_in);
                    for (i, &op) in ops.iter().enumerate() {
                        if matches!(op, FusedOp::Min | FusedOp::Max) {
                            let acc = acc_base + i * chains;
                            self.get(acc);
                            self.get(v_in);
                            self.simd(if matches!(op, FusedOp::Min) {
                                I16X8_MIN_U
                            } else {
                                I16X8_MAX_U
                            });
                            self.set(acc);
                        }
                    }
                }
                let needs_zero_tail = ops
                    .iter()
                    .any(|op| matches!(op, FusedOp::Sum | FusedOp::AtLeast(_)));
                if needs_zero_tail {
                    self.push_vec_padded(width - tail, tail, 0x00, v_in);
                    self.set(v_in);
                    for (i, &op) in ops.iter().enumerate() {
                        match op {
                            FusedOp::Sum => {
                                let acc = acc_base + i * chains;
                                self.get(acc);
                                self.get(v_in);
                                self.simd(I16X8_ADD_SAT_U);
                                self.set(acc);
                            }
                            FusedOp::AtLeast(_) => {
                                if let Some(Some(vk)) = thresh_locals.get(i) {
                                    let acc = acc_base + i * chains;
                                    self.get(acc);
                                    self.get(v_in);
                                    self.get(*vk);
                                    self.simd(I16X8_GE_U);
                                    self.simd(I16X8_SUB);
                                    self.set(acc);
                                }
                            }
                            FusedOp::Min | FusedOp::Max => {}
                        }
                    }
                }
            }
        }

        // Merge chains and horizontally reduce each op into `dst_base + i`.
        for (i, &op) in ops.iter().enumerate() {
            let base = acc_base + i * chains;
            let merge_op = match op {
                FusedOp::Min => I16X8_MIN_U,
                FusedOp::Max => I16X8_MAX_U,
                FusedOp::Sum => I16X8_ADD_SAT_U,
                FusedOp::AtLeast(_) => I16X8_ADD,
            };
            if chains == 4 {
                self.get(base);
                self.get(base + 1);
                self.simd(merge_op);
                self.get(base + 2);
                self.get(base + 3);
                self.simd(merge_op);
                self.simd(merge_op);
                self.set(base);
            } else {
                for next in 1..chains {
                    self.get(base);
                    self.get(base + next);
                    self.simd(merge_op);
                    self.set(base);
                }
            }
            match op {
                FusedOp::Min | FusedOp::Max | FusedOp::Sum => {
                    self.hreduce_u16(base, merge_op, dst_base + i);
                }
                FusedOp::AtLeast(_) => {
                    self.hsum_i16x8_u(base, v_in);
                    self.set(dst_base + i);
                }
            }
        }
        if fuse_erase { full } else { 0 }
    }

    fn hreduce_u16(&mut self, vec: usize, combine_op: usize, dst: usize) {
        for offset in [8u8, 4, 2] {
            let mut lanes = [0u8; 16];
            for (idx, slot) in lanes.iter_mut().enumerate() {
                *slot = offset + idx as u8;
            }
            self.get(vec);
            self.get(vec);
            self.get(vec);
            self.shuffle(&lanes);
            self.simd(combine_op);
            self.set(vec);
        }
        self.get(vec);
        self.simd(I16X8_EXTRACT_LANE_U);
        self.op(0);
        self.set(dst);
    }

    // Fused single-pass scalar reduction (pure Wasm 1.0).
    // Uses SWAR i64 when only Sum/AtLeast are present and width >= 8; otherwise
    // uses up to 4 independent i32 accumulator chains to break serial latency.
    fn reduce_fused_scalar(
        &mut self,
        width: usize,
        ops: &[FusedOp],
        dst_base: usize,
        chain_i32_base: usize,
        i64_base: usize,
        fuse_erase: bool,
    ) -> usize {
        if ops.is_empty() {
            return 0;
        }
        let has_minmax = ops
            .iter()
            .any(|op| matches!(op, FusedOp::Min | FusedOp::Max));
        if !has_minmax && width >= 8 {
            return self.reduce_fused_swar_i64(width, ops, dst_base, i64_base, fuse_erase);
        }

        let chains = if width >= 16 { 4 } else { 1 };
        // Peel first `chains` elements to initialize accumulators cleanly.
        for c in 0..chains {
            self.constant(0);
            self.load16(c * 2);
            self.set(READING);
            for (i, &op) in ops.iter().enumerate() {
                let acc = if chains == 1 {
                    dst_base + i
                } else {
                    chain_i32_base + i * chains + c
                };
                match op {
                    FusedOp::Min | FusedOp::Max | FusedOp::Sum => {
                        self.get(READING);
                        self.set(acc);
                    }
                    FusedOp::AtLeast(k) => {
                        self.get(READING);
                        self.constant(k.into());
                        self.op(I32_GE_U);
                        self.set(acc);
                    }
                }
            }
        }

        let start_byte = chains * 2;
        let unroll = if width >= 64 { 8 } else { UNROLL };
        self.walk_range(start_byte, width * 2, 2, unroll, |c, pos| {
            c.load16(pos);
            c.set(READING);
            let lane_idx = (pos / 2) % chains;
            for (i, &op) in ops.iter().enumerate() {
                let acc = if chains == 1 {
                    dst_base + i
                } else {
                    chain_i32_base + i * chains + lane_idx
                };
                match op {
                    FusedOp::Min => c.choose(acc, READING, I32_LT_U),
                    FusedOp::Max => c.choose(acc, READING, I32_GT_U),
                    FusedOp::Sum => {
                        c.get(acc);
                        c.get(READING);
                        c.op(I32_ADD);
                    }
                    FusedOp::AtLeast(k) => {
                        c.get(acc);
                        c.get(READING);
                        c.constant(k.into());
                        c.op(I32_GE_U);
                        c.op(I32_ADD);
                    }
                }
                c.set(acc);
            }
        });

        for (i, &op) in ops.iter().enumerate() {
            if chains > 1 {
                let base = chain_i32_base + i * chains;
                match op {
                    FusedOp::Min => {
                        self.choose(base, base + 1, I32_LT_U);
                        self.set(base);
                        self.choose(base + 2, base + 3, I32_LT_U);
                        self.set(base + 2);
                        self.choose(base, base + 2, I32_LT_U);
                        self.set(dst_base + i);
                    }
                    FusedOp::Max => {
                        self.choose(base, base + 1, I32_GT_U);
                        self.set(base);
                        self.choose(base + 2, base + 3, I32_GT_U);
                        self.set(base + 2);
                        self.choose(base, base + 2, I32_GT_U);
                        self.set(dst_base + i);
                    }
                    FusedOp::Sum | FusedOp::AtLeast(_) => {
                        self.get(base);
                        self.get(base + 1);
                        self.op(I32_ADD);
                        self.get(base + 2);
                        self.get(base + 3);
                        self.op(I32_ADD);
                        self.op(I32_ADD);
                        self.set(dst_base + i);
                    }
                }
            }
            if matches!(op, FusedOp::Sum) {
                self.clamp_u16(dst_base + i);
            }
        }
        0
    }

    // Pure Wasm 1.0 SWAR i64 single-pass reduction for Sum and AtLeast(k > 0).
    // Processes 4 u16 readings per i64.load with 2 independent accumulators.
    fn reduce_fused_swar_i64(
        &mut self,
        width: usize,
        ops: &[FusedOp],
        dst_base: usize,
        i64_base: usize,
        fuse_erase: bool,
    ) -> usize {
        let full = width / 4 * 8;
        let w_loc = i64_base;
        let lo16_loc = i64_base + 1;
        let hi15_loc = i64_base + 2;
        let acc_base = i64_base + 3;
        let has_sum = ops.iter().any(|op| matches!(op, FusedOp::Sum));
        let has_at_least = ops.iter().any(|op| matches!(op, FusedOp::AtLeast(_)));
        if has_sum {
            self.constant_i64(SWAR_LO16);
            self.set(lo16_loc);
        }
        if has_at_least {
            self.constant_i64(SWAR_HI15);
            self.set(hi15_loc);
        }
        for i in 0..ops.len() {
            self.constant_i64(0);
            self.tee(acc_base + 2 * i);
            self.set(acc_base + 2 * i + 1);
        }
        let unroll = if full >= 256 { 8 } else { UNROLL };
        self.walk_range(0, full, 8, unroll, |c, pos| {
            let bank = (pos / 8) & 1;
            if fuse_erase {
                c.tee(READING);
            }
            c.load64(pos);
            c.set(w_loc);
            if fuse_erase {
                c.get(READING);
                c.constant_i64(0);
                c.memory_aligned(I64_STORE, 3, pos);
            }
            for (i, &op) in ops.iter().enumerate() {
                let acc = acc_base + 2 * i + bank;
                match op {
                    FusedOp::Sum => {
                        c.get(acc);
                        c.get(w_loc);
                        c.get(lo16_loc);
                        c.op(I64_AND);
                        c.op(I64_ADD);
                        c.get(w_loc);
                        c.constant_i64(16);
                        c.op(I64_SHR_U);
                        c.get(lo16_loc);
                        c.op(I64_AND);
                        c.op(I64_ADD);
                        c.set(acc);
                    }
                    FusedOp::AtLeast(k) => {
                        // In each 16-bit lane: t15 = 1 iff (w & 0x7fff) >= (k & 0x7fff).
                        // For k < 32768: w >= k iff w15 | t15.
                        // For k >= 32768: w >= k iff w15 & t15.
                        let k_lo = i64::from(k & 0x7fff) * SWAR_SPLAT;
                        c.get(acc);
                        c.get(w_loc);
                        c.get(w_loc);
                        c.get(hi15_loc);
                        c.op(I64_OR);
                        if k_lo != 0 {
                            c.constant_i64(k_lo);
                            c.op(I64_SUB);
                        }
                        c.op(if k >= 32768 { I64_AND } else { I64_OR });
                        c.get(hi15_loc);
                        c.op(I64_AND);
                        c.constant_i64(15);
                        c.op(I64_SHR_U);
                        c.op(I64_ADD);
                        c.set(acc);
                    }
                    FusedOp::Min | FusedOp::Max => {}
                }
            }
        });

        for (i, &op) in ops.iter().enumerate() {
            let a0 = acc_base + 2 * i;
            let a1 = a0 + 1;
            match op {
                FusedOp::Sum => {
                    self.get(a0);
                    self.get(a1);
                    self.op(I64_ADD);
                    self.tee(w_loc);
                    self.op(I32_WRAP_I64);
                    self.get(w_loc);
                    self.constant_i64(32);
                    self.op(I64_SHR_U);
                    self.op(I32_WRAP_I64);
                    self.op(I32_ADD);
                    self.set(dst_base + i);
                }
                FusedOp::AtLeast(_) => {
                    self.get(a0);
                    self.get(a1);
                    self.op(I64_ADD);
                    self.constant_i64(SWAR_SPLAT);
                    self.op(I64_MUL);
                    self.constant_i64(48);
                    self.op(I64_SHR_U);
                    self.op(I32_WRAP_I64);
                    self.set(dst_base + i);
                }
                FusedOp::Min | FusedOp::Max => {}
            }
        }

        // Scalar tail for `width % 4` remaining elements.
        self.walk_range(full, width * 2, 2, 1, |c, pos| {
            c.load16(pos);
            c.set(READING);
            for (i, &op) in ops.iter().enumerate() {
                c.get(dst_base + i);
                c.get(READING);
                if let FusedOp::AtLeast(k) = op {
                    c.constant(k.into());
                    c.op(I32_GE_U);
                }
                c.op(I32_ADD);
                c.set(dst_base + i);
            }
        });

        for (i, &op) in ops.iter().enumerate() {
            if matches!(op, FusedOp::Sum) {
                self.clamp_u16(dst_base + i);
            }
        }
        if fuse_erase { full } else { 0 }
    }

    fn clamp_u16(&mut self, local: usize) {
        self.constant(65535);
        self.set(CANDIDATE);
        self.choose(local, CANDIDATE, I32_LT_U);
        self.set(local);
    }

    // ---- In-register SIMD sorting networks for widths 5..=64 ----

    fn v128_cs(&mut self, a: usize, b: usize) {
        self.get(a);
        self.get(b);
        self.simd(I16X8_MIN_U);
        self.get(a);
        self.get(b);
        self.simd(I16X8_MAX_U);
        self.set(b);
        self.set(a);
    }

    fn v128_cs_desc(&mut self, a: usize, b: usize) {
        self.get(a);
        self.get(b);
        self.simd(I16X8_MAX_U);
        self.get(a);
        self.get(b);
        self.simd(I16X8_MIN_U);
        self.set(b);
        self.set(a);
    }

    fn v128_rev_u16(&mut self, a: usize) {
        self.get(a);
        self.get(a);
        self.shuffle(&REV_U16);
        self.set(a);
    }

    fn inlane_stage(
        &mut self,
        v: usize,
        tmp: usize,
        swap_mask: &[u8; 16],
        select_mask: &[u8; 16],
        asc: bool,
    ) {
        self.get(v);
        self.get(v);
        self.shuffle(swap_mask);
        self.set(tmp);
        self.get(v);
        self.get(tmp);
        self.simd(if asc { I16X8_MIN_U } else { I16X8_MAX_U });
        self.get(v);
        self.get(tmp);
        self.simd(if asc { I16X8_MAX_U } else { I16X8_MIN_U });
        self.v128_const(select_mask);
        self.simd(V128_BITSELECT);
        self.set(v);
    }

    fn inlane_stage_local_mask(
        &mut self,
        v: usize,
        tmp: usize,
        swap_mask: &[u8; 16],
        mask_local: usize,
        asc: bool,
    ) {
        self.get(v);
        self.get(v);
        self.shuffle(swap_mask);
        self.set(tmp);
        self.get(v);
        self.get(tmp);
        self.simd(if asc { I16X8_MIN_U } else { I16X8_MAX_U });
        self.get(v);
        self.get(tmp);
        self.simd(if asc { I16X8_MAX_U } else { I16X8_MIN_U });
        self.get(mask_local);
        self.simd(V128_BITSELECT);
        self.set(v);
    }

    fn bitonic_merge8_inlane(&mut self, v: usize, tmp: usize, m2: usize, m1: usize, asc: bool) {
        // d = 4
        self.get(v);
        self.get(v);
        self.shuffle(&SWAP_HALVES);
        self.set(tmp);
        self.get(v);
        self.get(tmp);
        self.simd(I16X8_MIN_U);
        self.get(v);
        self.get(tmp);
        self.simd(I16X8_MAX_U);
        self.shuffle(if asc { &BLEND4_ASC } else { &BLEND4_DESC });
        self.set(v);
        // d = 2, d = 1
        self.inlane_stage_local_mask(v, tmp, &SWAP2_U16, m2, asc);
        self.inlane_stage_local_mask(v, tmp, &SWAP1_U16, m1, asc);
    }

    fn sort8_inlane(&mut self, v: usize, tmp: usize, m2: usize, m1: usize, asc: bool) {
        self.inlane_stage(v, tmp, &SWAP1_U16, &MASK_S1, true);
        self.inlane_stage(v, tmp, &SWAP2_U16, &MASK_S2, true);
        self.inlane_stage(v, tmp, &SWAP1_U16, &MASK_S3, true);
        self.bitonic_merge8_inlane(v, tmp, m2, m1, asc);
    }

    // 8x8 transpose of i16x8 vectors from `src..src+8` into `dst..dst+8`.
    // Clobbers `src..src+8`.
    fn transpose8x8(&mut self, src: usize, dst: usize) {
        for p in 0..4 {
            let a = src + 2 * p;
            let b = a + 1;
            self.get(a);
            self.get(b);
            self.shuffle(&ZIP_LO16);
            self.set(dst + 2 * p);
            self.get(a);
            self.get(b);
            self.shuffle(&ZIP_HI16);
            self.set(dst + 2 * p + 1);
        }
        for (idx, (a, b)) in [(0, 2), (1, 3), (4, 6), (5, 7)].into_iter().enumerate() {
            self.get(dst + a);
            self.get(dst + b);
            self.shuffle(&ZIP_LO32);
            self.set(src + 2 * idx);
            self.get(dst + a);
            self.get(dst + b);
            self.shuffle(&ZIP_HI32);
            self.set(src + 2 * idx + 1);
        }
        for p in 0..4 {
            self.get(src + p);
            self.get(src + p + 4);
            self.shuffle(&ZIP_LO64);
            self.set(dst + 2 * p);
            self.get(src + p);
            self.get(src + p + 4);
            self.shuffle(&ZIP_HI64);
            self.set(dst + 2 * p + 1);
        }
    }

    fn bitonic8_rows_via_transpose(&mut self, v: usize, t: usize) {
        self.transpose8x8(v, t);
        for d in [4, 2, 1] {
            for base in (0..8).step_by(2 * d) {
                for off in 0..d {
                    self.v128_cs(t + base + off, t + base + off + d);
                }
            }
        }
        self.transpose8x8(t, v);
    }

    // Merge two ascending 4-tuples `[a0..a3 | b0..b3]` inside `v` into one
    // sorted 8-tuple (ascending if `asc`, descending if `!asc`).
    fn merge_4x2_to_8(&mut self, v: usize, tmp: usize, m2: usize, m1: usize, asc: bool) {
        self.get(v);
        self.get(v);
        self.shuffle(&REV_U16);
        self.set(tmp);
        self.get(v);
        self.get(tmp);
        self.simd(I16X8_MIN_U);
        self.get(v);
        self.get(tmp);
        self.simd(I16X8_MAX_U);
        self.shuffle(if asc { &BLEND4_ASC } else { &BLEND4_DESC });
        self.set(v);
        self.inlane_stage_local_mask(v, tmp, &SWAP2_U16, m2, asc);
        self.inlane_stage_local_mask(v, tmp, &SWAP1_U16, m1, asc);
    }

    // Sort `width` (5..=64) readings into `v..v+sort_vecs` padded with u16::MAX.
    // Uses `scratch` (3 locals for width <= 16, 4 locals for width 17..=32, 8 locals for 33..=64).
    fn sort_simd(&mut self, width: usize, v: usize, scratch: usize) {
        let count_for = |vec_idx: usize| width.saturating_sub(vec_idx * 8).min(8);
        if width <= 8 {
            let (tmp, m2, m1) = (scratch, scratch + 1, scratch + 2);
            self.v128_const(&MASK_M2);
            self.set(m2);
            self.v128_const(&MASK_M1);
            self.set(m1);
            self.push_vec_padded(0, width, 0xff, tmp);
            self.set(v);
            self.sort8_inlane(v, tmp, m2, m1, true);
        } else if width <= 16 {
            let (tmp, m2, m1) = (scratch, scratch + 1, scratch + 2);
            self.v128_const(&MASK_M2);
            self.set(m2);
            self.v128_const(&MASK_M1);
            self.set(m1);
            for i in 0..2 {
                self.push_vec_padded(i * 8, count_for(i), 0xff, tmp);
                self.set(v + i);
            }
            self.sort8_inlane(v, tmp, m2, m1, true);
            self.sort8_inlane(v + 1, tmp, m2, m1, false);
            self.v128_cs(v, v + 1);
            self.bitonic_merge8_inlane(v, tmp, m2, m1, true);
            self.bitonic_merge8_inlane(v + 1, tmp, m2, m1, true);
        } else if width <= 32 {
            // 17..=32: 4-vector column sort + 4x4 double-transpose -> 8 sorted
            // 4-tuples, merged to 8 -> 16 -> 32 via bitonic merges.
            let t = scratch;
            for i in 0..4 {
                self.push_vec_padded(i * 8, count_for(i), 0xff, v);
                self.set(t + i);
            }
            for (a, b) in [(0, 1), (2, 3), (0, 2), (1, 3), (1, 2)] {
                self.v128_cs(t + a, t + b);
            }
            // Double 4x4 transpose: t0..t3 -> v0..v3 (each holds two sorted 4-tuples).
            self.get(t);
            self.get(t + 1);
            self.shuffle(&ZIP_LO16);
            self.set(v);
            self.get(t);
            self.get(t + 1);
            self.shuffle(&ZIP_HI16);
            self.set(v + 1);
            self.get(t + 2);
            self.get(t + 3);
            self.shuffle(&ZIP_LO16);
            self.set(v + 2);
            self.get(t + 2);
            self.get(t + 3);
            self.shuffle(&ZIP_HI16);
            self.set(v + 3);
            self.get(v);
            self.get(v + 2);
            self.shuffle(&ZIP_LO32);
            self.set(t);
            self.get(v);
            self.get(v + 2);
            self.shuffle(&ZIP_HI32);
            self.set(t + 1);
            self.get(v + 1);
            self.get(v + 3);
            self.shuffle(&ZIP_LO32);
            self.set(t + 2);
            self.get(v + 1);
            self.get(v + 3);
            self.shuffle(&ZIP_HI32);
            self.set(t + 3);
            for i in 0..4 {
                self.get(t + i);
                self.set(v + i);
            }
            let (tmp, m2, m1) = (scratch, scratch + 1, scratch + 2);
            self.v128_const(&MASK_M2);
            self.set(m2);
            self.v128_const(&MASK_M1);
            self.set(m1);
            // Merge 4 -> 8: v0, v2 asc; v1, v3 desc
            self.merge_4x2_to_8(v, tmp, m2, m1, true);
            self.merge_4x2_to_8(v + 1, tmp, m2, m1, false);
            self.merge_4x2_to_8(v + 2, tmp, m2, m1, true);
            self.merge_4x2_to_8(v + 3, tmp, m2, m1, false);
            // Merge 8 -> 16: (v0,v1) asc, (v2,v3) desc
            self.v128_cs(v, v + 1);
            self.v128_cs_desc(v + 2, v + 3);
            self.bitonic_merge8_inlane(v, tmp, m2, m1, true);
            self.bitonic_merge8_inlane(v + 1, tmp, m2, m1, true);
            self.bitonic_merge8_inlane(v + 2, tmp, m2, m1, false);
            self.bitonic_merge8_inlane(v + 3, tmp, m2, m1, false);
            // Merge 16 -> 32: (v0..v3) asc
            self.v128_cs(v, v + 2);
            self.v128_cs(v + 1, v + 3);
            self.v128_cs(v, v + 1);
            self.v128_cs(v + 2, v + 3);
            for i in 0..4 {
                self.bitonic_merge8_inlane(v + i, tmp, m2, m1, true);
            }
        } else {
            // 33..=64: 8-vector 8x8 transpose bitonic sort in v..v+8 using t..t+8.
            let t = scratch;
            for i in 0..8 {
                self.push_vec_padded(i * 8, count_for(i), 0xff, v);
                self.set(t + i);
            }
            for (a, b) in SORT8_NET {
                self.v128_cs(t + a, t + b);
            }
            self.transpose8x8(t, v);
            // Phase 1: merge 8 -> 16
            for i in [1, 3, 5, 7] {
                self.v128_rev_u16(v + i);
            }
            for i in [0, 2, 4, 6] {
                self.v128_cs(v + i, v + i + 1);
            }
            self.bitonic8_rows_via_transpose(v, t);
            // Phase 2: merge 16 -> 32
            for i in [2, 3, 6, 7] {
                self.v128_rev_u16(v + i);
            }
            for (a, b) in [(2, 3), (6, 7)] {
                self.get(v + a);
                self.set(t);
                self.get(v + b);
                self.set(v + a);
                self.get(t);
                self.set(v + b);
            }
            for (a, b) in [
                (0, 2),
                (1, 3),
                (4, 6),
                (5, 7),
                (0, 1),
                (2, 3),
                (4, 5),
                (6, 7),
            ] {
                self.v128_cs(v + a, v + b);
            }
            self.bitonic8_rows_via_transpose(v, t);
            // Phase 3: merge 32 -> 64
            for i in [4, 5, 6, 7] {
                self.v128_rev_u16(v + i);
            }
            for (a, b) in [(4, 7), (5, 6)] {
                self.get(v + a);
                self.set(t);
                self.get(v + b);
                self.set(v + a);
                self.get(t);
                self.set(v + b);
            }
            for (a, b) in [
                (0, 4),
                (1, 5),
                (2, 6),
                (3, 7),
                (0, 2),
                (1, 3),
                (4, 6),
                (5, 7),
                (0, 1),
                (2, 3),
                (4, 5),
                (6, 7),
            ] {
                self.v128_cs(v + a, v + b);
            }
            self.bitonic8_rows_via_transpose(v, t);
        }
    }

    // ---- OrderStatistic (interior rank selection) ----

    // Register-resident 2-bit/pass byte-split i8x16 search for SIMD widths 65..=128.
    // Resolves all 16 bits in 8 iterations (4 hi + 4 lo) with zero memory loads
    // inside the loops. Non-destructive (does not overwrite input memory).
    fn rank_simd_reg(&mut self, width: usize, rank: u16, dst: usize, v: usize) {
        let pairs = width.div_ceil(16);
        let hi_base = v;
        let lo_base = v + pairs;
        let vc1 = lo_base + pairs;
        let vc2 = vc1 + 1;
        let vc3 = vc1 + 2;
        let a1 = vc1 + 3;
        let a2 = vc1 + 4;
        let a3 = vc1 + 5;
        let v0 = vc1 + 6;
        let v1 = vc1 + 7;

        for p in 0..pairs {
            let start = p * 16;
            let rem = width - start;
            self.push_vec_padded(start, rem.min(8), 0xff, v1);
            self.set(v0);
            self.push_vec_padded(start + 8, rem.saturating_sub(8).min(8), 0xff, a1);
            self.set(v1);
            self.get(v0);
            self.get(v1);
            self.shuffle(&UZP2);
            self.set(hi_base + p);
            self.get(v0);
            self.get(v1);
            self.shuffle(&UZP1);
            self.set(lo_base + p);
        }

        // Top 8 bits: 4 iterations with step = 64, 16, 4, 1 (in TMP1).
        // i32 locals: TMP0 = hi, BELOW = base_below, CURSOR = c1, READING = c2, CANDIDATE = c3.
        self.constant(0);
        self.tee(TMP0);
        self.set(BELOW);
        self.constant(64);
        self.set(TMP1);
        self.0.extend([LOOP, VOID]);
        // c1 = hi | step, c2 = hi | (step << 1), c3 = c1 | (step << 1)
        self.get(TMP0);
        self.get(TMP1);
        self.op(I32_OR);
        self.tee(CURSOR);
        self.simd(I8X16_SPLAT);
        self.set(vc1);
        self.get(TMP1);
        self.constant(1);
        self.op(I32_SHL);
        self.tee(TMP2); // step << 1
        self.get(TMP0);
        self.op(I32_OR);
        self.tee(READING);
        self.simd(I8X16_SPLAT);
        self.set(vc2);
        self.get(CURSOR);
        self.get(TMP2);
        self.op(I32_OR);
        self.tee(CANDIDATE);
        self.simd(I8X16_SPLAT);
        self.set(vc3);
        self.v128_const(&[0; 16]);
        self.tee(a1);
        self.tee(a2);
        self.set(a3);
        for p in 0..pairs {
            for (acc, vc) in [(a1, vc1), (a2, vc2), (a3, vc3)] {
                self.get(acc);
                self.get(hi_base + p);
                self.get(vc);
                self.simd(I8X16_LT_U);
                self.simd(I8X16_SUB);
                self.set(acc);
            }
        }
        for (cand_loc, acc) in [(CURSOR, a1), (READING, a2), (CANDIDATE, a3)] {
            self.hsum_i8x16_accs(&[acc], v0);
            self.set(TMP2);
            self.get(cand_loc);
            self.get(TMP0);
            self.get(TMP2);
            self.constant(rank.into());
            self.op(I32_LE_U);
            self.op(SELECT);
            self.set(TMP0);
            self.get(TMP2);
            self.get(BELOW);
            self.get(TMP2);
            self.constant(rank.into());
            self.op(I32_LE_U);
            self.op(SELECT);
            self.set(BELOW);
        }
        self.get(TMP1);
        self.constant(2);
        self.op(I32_SHR_U);
        self.tee(TMP1);
        self.0.extend([BR_IF, 0, END]);

        // rem = rank - base_below (in BELOW). Mask non-matching low bytes to 0xff.
        self.constant(rank.into());
        self.get(BELOW);
        self.op(I32_SUB);
        self.set(BELOW);
        self.get(TMP0);
        self.simd(I8X16_SPLAT);
        self.set(v0);
        self.v128_const(&[0xff; 16]);
        self.set(v1);
        for p in 0..pairs {
            self.get(lo_base + p);
            self.get(v1);
            self.get(hi_base + p);
            self.get(v0);
            self.simd(I8X16_EQ);
            self.simd(V128_BITSELECT);
            self.set(lo_base + p);
        }

        // Bottom 8 bits: 4 iterations with step = 64, 16, 4, 1.
        self.constant(0);
        self.set(dst);
        self.constant(64);
        self.set(TMP1);
        self.0.extend([LOOP, VOID]);
        self.get(dst);
        self.get(TMP1);
        self.op(I32_OR);
        self.tee(CURSOR);
        self.simd(I8X16_SPLAT);
        self.set(vc1);
        self.get(TMP1);
        self.constant(1);
        self.op(I32_SHL);
        self.tee(TMP2);
        self.get(dst);
        self.op(I32_OR);
        self.tee(READING);
        self.simd(I8X16_SPLAT);
        self.set(vc2);
        self.get(CURSOR);
        self.get(TMP2);
        self.op(I32_OR);
        self.tee(CANDIDATE);
        self.simd(I8X16_SPLAT);
        self.set(vc3);
        self.v128_const(&[0; 16]);
        self.tee(a1);
        self.tee(a2);
        self.set(a3);
        for p in 0..pairs {
            for (acc, vc) in [(a1, vc1), (a2, vc2), (a3, vc3)] {
                self.get(acc);
                self.get(lo_base + p);
                self.get(vc);
                self.simd(I8X16_LT_U);
                self.simd(I8X16_SUB);
                self.set(acc);
            }
        }
        for (cand_loc, acc) in [(CURSOR, a1), (READING, a2), (CANDIDATE, a3)] {
            self.get(cand_loc);
            self.get(dst);
            self.hsum_i8x16_accs(&[acc], v0);
            self.get(BELOW);
            self.op(I32_LE_U);
            self.op(SELECT);
            self.set(dst);
        }
        self.get(TMP1);
        self.constant(2);
        self.op(I32_SHR_U);
        self.tee(TMP1);
        self.0.extend([BR_IF, 0, END]);

        self.get(TMP0);
        self.constant(8);
        self.op(I32_SHL);
        self.get(dst);
        self.op(I32_OR);
        self.set(dst);
    }

    // In-place packed i8x16 byte-split binary search for SIMD widths > 128.
    // Deinterleaves [0..packed_bytes] in place and zeroes all `packed_bytes`
    // across Pass 9 and Pass 16, leaving only [packed_bytes..2*width] to erase.
    // Returns `packed_bytes` (the prefix already zeroed).
    fn rank_simd_in_place(&mut self, width: usize, rank: u16, dst: usize, v: usize) -> usize {
        let pairs = width / 16;
        let packed_bytes = pairs * 32;
        let tail = width % 16;

        let vcand = v;
        let a0 = v + 1;
        let a1 = v + 2;
        let a2 = v + 3;
        let a3 = v + 4;
        let v0 = v + 5;
        let v1 = v + 6;
        let v_h = v + 7;
        let v_ff = v + 8;
        let v_zero = v + 9;
        let tail_hi = v + 10;
        let tail_lo = v + 11;

        self.v128_const(&[0; 16]);
        self.set(v_zero);
        self.v128_const(&[0xff; 16]);
        self.set(v_ff);

        // Load optional 1..15 element tail once into 0xff-padded byte vectors.
        if tail > 0 {
            let start = pairs * 16;
            self.push_vec_padded(start, tail.min(8), 0xff, v1);
            self.set(v0);
            self.push_vec_padded(start + 8, tail.saturating_sub(8), 0xff, v_h);
            self.set(v1);
            self.get(v0);
            self.get(v1);
            self.shuffle(&UZP2);
            self.set(tail_hi);
            self.get(v0);
            self.get(v1);
            self.shuffle(&UZP1);
            self.set(tail_lo);
        }

        let accs = [a0, a1, a2, a3];
        let zero_accs = |c: &mut Self| {
            c.get(v_zero);
            c.tee(a0);
            c.tee(a1);
            c.tee(a2);
            c.set(a3);
        };

        // Pass 1: deinterleave [32*i, 32*i+16] -> (hi at 32*i, lo at 32*i+16)
        // while testing bit 7 of hi (cand = 128).
        self.constant(128);
        self.simd(I8X16_SPLAT);
        self.set(vcand);
        zero_accs(self);
        self.walk_range(0, packed_bytes, 32, UNROLL, |c, pos| {
            let acc = a0 + (pos / 32) % UNROLL;
            c.tee(READING);
            c.v128_load(4, pos);
            c.set(v0);
            c.get(READING);
            c.v128_load(4, pos + 16);
            c.set(v1);
            c.get(READING);
            c.get(v0);
            c.get(v1);
            c.shuffle(&UZP2);
            c.tee(v_h);
            c.v128_store(4, pos);
            c.get(acc);
            c.get(v_h);
            c.get(vcand);
            c.simd(I8X16_LT_U);
            c.simd(I8X16_SUB);
            c.set(acc);
            c.get(READING);
            c.get(v0);
            c.get(v1);
            c.shuffle(&UZP1);
            c.v128_store(4, pos + 16);
        });
        if tail > 0 {
            self.get(a3);
            self.get(tail_hi);
            self.get(vcand);
            self.simd(I8X16_LT_U);
            self.simd(I8X16_SUB);
            self.set(a3);
        }
        self.hsum_i8x16_accs(&accs, v0);
        self.set(TMP2);
        self.constant(128);
        self.constant(0);
        self.get(TMP2);
        self.constant(rank.into());
        self.op(I32_LE_U);
        self.op(SELECT);
        self.set(TMP0); // hi
        self.get(TMP2);
        self.constant(0);
        self.get(TMP2);
        self.constant(rank.into());
        self.op(I32_LE_U);
        self.op(SELECT);
        self.set(BELOW); // base_below

        // Passes 2..8: bits 6..0 of hi (stride 32, 8x unrolled into 4 accs).
        let fast_unroll = if packed_bytes >= 512 { 8 } else { UNROLL };
        self.constant(64);
        self.set(TMP1);
        self.0.extend([LOOP, VOID]);
        self.get(TMP0);
        self.get(TMP1);
        self.op(I32_OR);
        self.tee(CANDIDATE);
        self.simd(I8X16_SPLAT);
        self.set(vcand);
        zero_accs(self);
        self.walk_range(0, packed_bytes, 32, fast_unroll, |c, pos| {
            let acc = a0 + (pos / 32) % UNROLL;
            c.v128_load(4, pos);
            c.set(v0);
            c.get(acc);
            c.get(v0);
            c.get(vcand);
            c.simd(I8X16_LT_U);
            c.simd(I8X16_SUB);
            c.set(acc);
        });
        if tail > 0 {
            self.get(a3);
            self.get(tail_hi);
            self.get(vcand);
            self.simd(I8X16_LT_U);
            self.simd(I8X16_SUB);
            self.set(a3);
        }
        self.hsum_i8x16_accs(&accs, v0);
        self.set(TMP2);
        self.get(CANDIDATE);
        self.get(TMP0);
        self.get(TMP2);
        self.constant(rank.into());
        self.op(I32_LE_U);
        self.op(SELECT);
        self.set(TMP0);
        self.get(TMP2);
        self.get(BELOW);
        self.get(TMP2);
        self.constant(rank.into());
        self.op(I32_LE_U);
        self.op(SELECT);
        self.set(BELOW);
        self.get(TMP1);
        self.constant(1);
        self.op(I32_SHR_U);
        self.tee(TMP1);
        self.0.extend([BR_IF, 0, END]);

        // rem = rank - base_below (in BELOW); v_h = splat(hi).
        self.constant(rank.into());
        self.get(BELOW);
        self.op(I32_SUB);
        self.set(BELOW);
        self.get(TMP0);
        self.simd(I8X16_SPLAT);
        self.set(v_h);

        // Pass 9: mask lo with (hi == H ? lo : 0xff), store at 32*i, ZERO 32*i+16,
        // and test bit 7 of lo (cand = 128).
        self.constant(128);
        self.simd(I8X16_SPLAT);
        self.set(vcand);
        zero_accs(self);
        self.walk_range(0, packed_bytes, 32, UNROLL, |c, pos| {
            let acc = a0 + (pos / 32) % UNROLL;
            c.tee(READING);
            c.v128_load(4, pos + 16);
            c.get(v_ff);
            c.get(READING);
            c.v128_load(4, pos);
            c.get(v_h);
            c.simd(I8X16_EQ);
            c.simd(V128_BITSELECT);
            c.set(v0);
            c.get(READING);
            c.get(v0);
            c.v128_store(4, pos);
            c.get(READING);
            c.get(v_zero);
            c.v128_store(4, pos + 16);
            c.get(acc);
            c.get(v0);
            c.get(vcand);
            c.simd(I8X16_LT_U);
            c.simd(I8X16_SUB);
            c.set(acc);
        });
        if tail > 0 {
            self.get(tail_lo);
            self.get(v_ff);
            self.get(tail_hi);
            self.get(v_h);
            self.simd(I8X16_EQ);
            self.simd(V128_BITSELECT);
            self.set(tail_lo);
            self.get(a3);
            self.get(tail_lo);
            self.get(vcand);
            self.simd(I8X16_LT_U);
            self.simd(I8X16_SUB);
            self.set(a3);
        }
        self.hsum_i8x16_accs(&accs, v0);
        self.set(TMP2);
        self.constant(128);
        self.constant(0);
        self.get(TMP2);
        self.get(BELOW);
        self.op(I32_LE_U);
        self.op(SELECT);
        self.set(dst); // lo

        // Passes 10..15: bits 6..1 of lo_masked (stride 32, 8x unrolled).
        self.constant(64);
        self.set(TMP1);
        self.0.extend([LOOP, VOID]);
        self.get(dst);
        self.get(TMP1);
        self.op(I32_OR);
        self.tee(CANDIDATE);
        self.simd(I8X16_SPLAT);
        self.set(vcand);
        zero_accs(self);
        self.walk_range(0, packed_bytes, 32, fast_unroll, |c, pos| {
            let acc = a0 + (pos / 32) % UNROLL;
            c.v128_load(4, pos);
            c.set(v0);
            c.get(acc);
            c.get(v0);
            c.get(vcand);
            c.simd(I8X16_LT_U);
            c.simd(I8X16_SUB);
            c.set(acc);
        });
        if tail > 0 {
            self.get(a3);
            self.get(tail_lo);
            self.get(vcand);
            self.simd(I8X16_LT_U);
            self.simd(I8X16_SUB);
            self.set(a3);
        }
        self.hsum_i8x16_accs(&accs, v0);
        self.set(TMP2);
        self.get(CANDIDATE);
        self.get(dst);
        self.get(TMP2);
        self.get(BELOW);
        self.op(I32_LE_U);
        self.op(SELECT);
        self.set(dst);
        self.get(TMP1);
        self.constant(1);
        self.op(I32_SHR_U);
        self.tee(TMP1);
        self.constant(1);
        self.op(I32_GT_U);
        self.0.extend([BR_IF, 0, END]);

        // Pass 16: bit 0 of lo_masked AND zero the remaining 32*i vectors!
        self.get(dst);
        self.constant(1);
        self.op(I32_OR);
        self.tee(CANDIDATE);
        self.simd(I8X16_SPLAT);
        self.set(vcand);
        zero_accs(self);
        self.walk_range(0, packed_bytes, 32, fast_unroll, |c, pos| {
            let acc = a0 + (pos / 32) % UNROLL;
            c.tee(READING);
            c.v128_load(4, pos);
            c.set(v0);
            c.get(READING);
            c.get(v_zero);
            c.v128_store(4, pos);
            c.get(acc);
            c.get(v0);
            c.get(vcand);
            c.simd(I8X16_LT_U);
            c.simd(I8X16_SUB);
            c.set(acc);
        });
        if tail > 0 {
            self.get(a3);
            self.get(tail_lo);
            self.get(vcand);
            self.simd(I8X16_LT_U);
            self.simd(I8X16_SUB);
            self.set(a3);
        }
        self.hsum_i8x16_accs(&accs, v0);
        self.set(TMP2);
        self.get(CANDIDATE);
        self.get(dst);
        self.get(TMP2);
        self.get(BELOW);
        self.op(I32_LE_U);
        self.op(SELECT);
        self.set(dst);

        self.get(TMP0);
        self.constant(8);
        self.op(I32_SHL);
        self.get(dst);
        self.op(I32_OR);
        self.set(dst);
        packed_bytes
    }

    // Non-destructive hoisted-splat i16x8 binary search for multiple interior
    // ranks at SIMD widths > 128 (earlier ranks before the final in-place rank).
    fn rank_simd_nondestructive(&mut self, width: usize, rank: u16, dst: usize, v: usize) {
        let full = width / 8 * 16;
        let tail = width % 8;
        let vcand = v;
        let a0 = v + 1;
        let a1 = v + 2;
        let a2 = v + 3;
        let a3 = v + 4;
        let v_zero = v + 5;
        let v_tail = v + 6;
        let v_tmp = v + 7;

        self.v128_const(&[0; 16]);
        self.set(v_zero);
        if tail > 0 {
            self.push_vec_padded(width - tail, tail, 0xff, v_tmp);
            self.set(v_tail);
        }

        self.constant(0);
        self.set(dst);
        self.constant(1 << 15);
        self.set(TMP1);
        self.0.extend([LOOP, VOID]);
        self.get(dst);
        self.get(TMP1);
        self.op(I32_OR);
        self.tee(CANDIDATE);
        self.simd(I16X8_SPLAT);
        self.set(vcand);
        self.get(v_zero);
        self.tee(a0);
        self.tee(a1);
        self.tee(a2);
        self.set(a3);
        self.walk_range(0, full, 16, UNROLL, |c, pos| {
            let acc = a0 + (pos / 16) % UNROLL;
            c.v128_load(4, pos);
            c.set(v_tmp);
            c.get(acc);
            c.get(v_tmp);
            c.get(vcand);
            c.simd(I16X8_LT_U);
            c.simd(I16X8_SUB);
            c.set(acc);
        });
        if tail > 0 {
            // Padding lanes are 0xffff; cand is always in 1..=65535 so 0xffff < cand is false.
            self.get(a3);
            self.get(v_tail);
            self.get(vcand);
            self.simd(I16X8_LT_U);
            self.simd(I16X8_SUB);
            self.set(a3);
        }
        self.get(a0);
        self.get(a1);
        self.simd(I16X8_ADD);
        self.get(a2);
        self.get(a3);
        self.simd(I16X8_ADD);
        self.simd(I16X8_ADD);
        self.set(a0);
        self.hsum_i16x8_u(a0, v_tmp);
        self.set(BELOW);
        self.get(CANDIDATE);
        self.get(dst);
        self.get(BELOW);
        self.constant(rank.into());
        self.op(I32_LE_U);
        self.op(SELECT);
        self.set(dst);
        self.get(TMP1);
        self.constant(1);
        self.op(I32_SHR_U);
        self.tee(TMP1);
        self.0.extend([BR_IF, 0, END]);
    }

    // Pure Wasm 1.0 SWAR i64 binary search for scalar interior ranks.
    // Peels bit 15 (`w >= 32768` is simply `(w & hi15) >> 15`) and uses 4
    // independent i64 accumulators to break serial latency.
    fn rank_scalar_swar(&mut self, width: usize, rank: u16, dst: usize, i64_base: usize) {
        let full_words = width / 4 * 4;
        let full_bytes = full_words * 2;
        let hi15 = i64_base;
        let c_lo = i64_base + 1;
        let c_bit = i64_base + 2;
        let nc_bit = i64_base + 3;
        let a0 = i64_base + 4;
        let a1 = i64_base + 5;
        let a2 = i64_base + 6;
        let a3 = i64_base + 7;
        let w = i64_base + 8;
        let unroll = if full_bytes >= 256 { 8 } else { UNROLL };

        self.constant_i64(SWAR_HI15);
        self.set(hi15);

        // Bit 15 (cand = 32768): ge_mask is simply `(w & hi15) >> 15`.
        self.constant_i64(0);
        self.tee(a0);
        self.tee(a1);
        self.tee(a2);
        self.set(a3);
        self.walk_range(0, full_bytes, 8, unroll, |c, pos| {
            let acc = a0 + (pos / 8) % UNROLL;
            c.load64(pos);
            c.get(hi15);
            c.op(I64_AND);
            c.constant_i64(15);
            c.op(I64_SHR_U);
            c.get(acc);
            c.op(I64_ADD);
            c.set(acc);
        });
        self.constant(full_words);
        self.get(a0);
        self.get(a1);
        self.op(I64_ADD);
        self.get(a2);
        self.get(a3);
        self.op(I64_ADD);
        self.op(I64_ADD);
        self.constant_i64(SWAR_SPLAT);
        self.op(I64_MUL);
        self.constant_i64(48);
        self.op(I64_SHR_U);
        self.op(I32_WRAP_I64);
        self.op(I32_SUB);
        self.set(BELOW);
        self.walk_range(full_bytes, width * 2, 2, 1, |c, pos| {
            c.load16(pos);
            c.constant(32768);
            c.op(I32_LT_U);
            c.get(BELOW);
            c.op(I32_ADD);
            c.set(BELOW);
        });
        self.constant(32768);
        self.constant(0);
        self.get(BELOW);
        self.constant(rank.into());
        self.op(I32_LE_U);
        self.op(SELECT);
        self.set(dst);

        // Bits 14..0: c_bit and nc_bit are invariant across all 15 remaining bits!
        self.get(dst);
        self.constant(15);
        self.op(I32_SHR_U);
        self.op(I64_EXTEND_I32_U);
        self.get(hi15);
        self.op(I64_MUL);
        self.tee(c_bit);
        self.get(hi15);
        self.op(I64_XOR);
        self.set(nc_bit);

        self.constant(1 << 14);
        self.set(TMP1);
        self.0.extend([LOOP, VOID]);
        self.get(dst);
        self.get(TMP1);
        self.op(I32_OR);
        self.tee(CANDIDATE);
        // c_lo = ((cand & 0x7fff) as i64) * SWAR_SPLAT
        self.constant(0x7fff);
        self.op(I32_AND);
        self.op(I64_EXTEND_I32_U);
        self.constant_i64(SWAR_SPLAT);
        self.op(I64_MUL);
        self.set(c_lo);
        self.constant_i64(0);
        self.tee(a0);
        self.tee(a1);
        self.tee(a2);
        self.set(a3);
        self.walk_range(0, full_bytes, 8, unroll, |c, pos| {
            let acc = a0 + (pos / 8) % UNROLL;
            c.load64(pos);
            c.set(w);
            c.get(acc);
            c.get(w);
            c.get(c_bit);
            c.op(I64_XOR);
            c.get(w);
            c.get(hi15);
            c.op(I64_OR);
            c.get(c_lo);
            c.op(I64_SUB);
            c.op(I64_OR);
            c.get(w);
            c.get(nc_bit);
            c.op(I64_OR);
            c.op(I64_AND);
            c.get(hi15);
            c.op(I64_AND);
            c.constant_i64(15);
            c.op(I64_SHR_U);
            c.op(I64_ADD);
            c.set(acc);
        });
        // below = full_words - ge_count
        self.constant(full_words);
        self.get(a0);
        self.get(a1);
        self.op(I64_ADD);
        self.get(a2);
        self.get(a3);
        self.op(I64_ADD);
        self.op(I64_ADD);
        self.constant_i64(SWAR_SPLAT);
        self.op(I64_MUL);
        self.constant_i64(48);
        self.op(I64_SHR_U);
        self.op(I32_WRAP_I64);
        self.op(I32_SUB);
        self.set(BELOW);
        // Add scalar tail elements (`width % 4`).
        self.walk_range(full_bytes, width * 2, 2, 1, |c, pos| {
            c.load16(pos);
            c.get(CANDIDATE);
            c.op(I32_LT_U);
            c.get(BELOW);
            c.op(I32_ADD);
            c.set(BELOW);
        });
        self.get(CANDIDATE);
        self.get(dst);
        self.get(BELOW);
        self.constant(rank.into());
        self.op(I32_LE_U);
        self.op(SELECT);
        self.set(dst);
        self.get(TMP1);
        self.constant(1);
        self.op(I32_SHR_U);
        self.tee(TMP1);
        self.0.extend([BR_IF, 0, END]);
    }

    fn hit(&mut self, a: usize, b: usize, k: u16, dst: usize) {
        // Pair-coverage certificates need not order the two wires.
        self.get(dst);
        self.choose(a, b, I32_GT_U);
        self.choose(a, b, I32_LT_U);
        self.op(I32_SUB);
        self.constant(k.into());
        self.op(I32_GE_U);
        self.op(I32_OR);
        self.set(dst);
    }

    fn load_wires(&mut self, width: usize, base: usize) {
        for i in 0..width {
            self.constant(0);
            self.load16(2 * i);
            self.set(base + i);
        }
    }

    fn network_explicit(
        &mut self,
        width: usize,
        base: usize,
        steps: &[Step],
        threshold: Option<u16>,
        dst: usize,
    ) -> Result<(), String> {
        self.load_wires(width, base);
        for &step in steps {
            match step {
                Step::Compare(i, j) => self.compare(base + i, base + j),
                Step::Probe(i, j) => self.hit(base + i, base + j, threshold.ok_or(BAD)?, dst),
            }
        }
        let last = base + width - 1;
        if let Some(k) = threshold {
            self.hit(base, last, k, dst);
        } else {
            self.get(base);
            self.set(dst);
            self.get(last);
            self.set(dst + 1);
        }
        Ok(())
    }

    fn scalar(&mut self, src: usize, scalar: Scalar) {
        match scalar {
            Scalar::Min => self.get(src),
            Scalar::Max => self.get(src + 1),
            Scalar::Diff => {
                self.get(src + 1);
                self.get(src);
                self.op(I32_SUB);
            }
        }
    }

    fn project(&mut self, src: usize, parent: Observation, projection: Projection, dst: usize) {
        use Projection::*;
        let gap = |code: &mut Self| {
            if parent == Observation::Extrema {
                code.scalar(src, Scalar::Diff);
            } else {
                code.get(src);
            }
        };
        match projection {
            Identity => {
                self.get(src + 1);
                self.set(dst + 1);
                self.get(src);
            }
            Min | First => self.get(src),
            Max | Second => self.get(src + 1),
            Diff => gap(self),
            Threshold(k) => {
                gap(self);
                self.constant(k.into());
                self.op(I32_GE_U);
            }
            Bucket(width) => {
                gap(self);
                if width > 1 {
                    if width.is_power_of_two() {
                        self.constant(width.trailing_zeros() as usize);
                        self.op(I32_SHR_U);
                    } else {
                        self.constant(width.into());
                        self.op(I32_DIV_U);
                    }
                }
            }
            Not => {
                self.get(src);
                self.op(I32_EQZ);
            }
            And { at_least, below } => {
                if at_least >= below {
                    self.constant(0);
                } else if at_least == 0 {
                    gap(self);
                    self.constant(below.into());
                    self.op(I32_LT_U);
                } else {
                    // Unsigned wraparound range check: exact for all u16 inputs.
                    gap(self);
                    self.constant(at_least.into());
                    self.op(I32_SUB);
                    self.constant(usize::from(below - at_least));
                    self.op(I32_LT_U);
                }
            }
            Pair(a, b) => {
                self.scalar(src, b);
                self.set(dst + 1);
                self.scalar(src, a);
            }
        }
        self.set(dst);
    }
}

fn fused_simd_chains(full: usize, ops: &[FusedOp]) -> usize {
    let k_count = ops
        .iter()
        .filter(|op| matches!(op, FusedOp::AtLeast(_)))
        .count();
    if full >= 256 && ops.len() * UNROLL + k_count + 2 <= 24 {
        UNROLL
    } else if full >= 128 && ops.len() * 2 + k_count + 2 <= 24 {
        2
    } else {
        1
    }
}

fn fused_simd_vlocals(width: usize, ops: &[FusedOp]) -> usize {
    if ops.is_empty() {
        return 0;
    }
    if width < 8 {
        return 2;
    }
    let full = width / 8 * 16;
    let chains = fused_simd_chains(full, ops);
    let k_count = ops
        .iter()
        .filter(|op| matches!(op, FusedOp::AtLeast(_)))
        .count();
    k_count + ops.len() * chains + 2
}

enum DecodedNode {
    Scan,
    OrderStatistic(u16),
    SumClamped,
    CountAtLeast(u16),
    Project {
        parent: usize,
        projection: Projection,
    },
    TournamentEndpoints,
    ExplicitEndpoints(Vec<Step>),
    TournamentFlag(u16),
    ExplicitFlag {
        prefix: Vec<Step>,
        threshold: u16,
    },
}

/// Emit only from a deployed or replayed session. No public plan alone can
/// request code generation. The generated module contains no host bindings.
pub fn emit(session: &Session<'_>) -> Result<Vec<u8>, String> {
    compile(session, true)
}

/// Emit a module using only scalar instructions for engines without Wasm SIMD.
pub fn emit_scalar(session: &Session<'_>) -> Result<Vec<u8>, String> {
    compile(session, false)
}

fn compile(session: &Session<'_>, simd: bool) -> Result<Vec<u8>, String> {
    let width = session.width();
    let plan = session
        .service()
        .plan()
        .map_err(|e| format!("Cannot export graph ({e:?})."))?;

    // Decode all nodes upfront so we know exact tournament/network/fusion needs.
    let mut decoded = Vec::with_capacity(plan.nodes.len());
    for node in &plan.nodes {
        let entry = match node {
            GraphNode::Scan => DecodedNode::Scan,
            GraphNode::OrderStatistic(k) => DecodedNode::OrderStatistic(*k),
            GraphNode::SumClamped => DecodedNode::SumClamped,
            GraphNode::CountAtLeast(k) => DecodedNode::CountAtLeast(*k),
            GraphNode::Project { parent, projection } => DecodedNode::Project {
                parent: *parent,
                projection: *projection,
            },
            GraphNode::Endpoints { program, .. } => {
                if is_tournament(width, program) {
                    DecodedNode::TournamentEndpoints
                } else {
                    DecodedNode::ExplicitEndpoints(program.clone())
                }
            }
            GraphNode::Flag { frame } => {
                // Bound this independent decode by ingress, coverage replay
                // and the worst-case pair check for the public width.
                let coverage = width * (2 * width + MAX_STEPS + 1);
                let allowance = 1 + frame.len() + width + MAX_STEPS + coverage;
                let flag = verify_dynamic_width::<0>(
                    width,
                    frame,
                    CostMode::Oblivious,
                    &mut VerifyFuel::new(allowance),
                )
                .map_err(|e| format!("Cannot decode checked flag ({e:?})."))?;
                let prefix = flag.program().get(..flag.max_fuel() - width).ok_or(BAD)?;
                if is_tournament(width, prefix) {
                    DecodedNode::TournamentFlag(flag.threshold())
                } else {
                    DecodedNode::ExplicitFlag {
                        prefix: prefix.to_vec(),
                        threshold: flag.threshold(),
                    }
                }
            }
        };
        decoded.push(entry);
    }

    let interior_ranks = decoded
        .iter()
        .filter(|node| matches!(node, DecodedNode::OrderStatistic(k) if rank::interior(width, *k)))
        .count();

    // SIMD in-register sorting beats 16-pass selection for any interior rank up to width 64.
    let simd_sort = simd && (5..=64).contains(&width) && interior_ranks >= 1;
    let scalar_sort = !simd_sort && rank::use_network(width, interior_ranks);
    let sort = simd_sort || scalar_sort;

    let has_explicit_network = decoded.iter().any(|node| {
        matches!(
            node,
            DecodedNode::ExplicitEndpoints(_) | DecodedNode::ExplicitFlag { .. }
        )
    });
    let small_sort_fused = scalar_sort && width <= 4 && !has_explicit_network;

    // Collect deduplicated single-pass reductions needed from raw input.
    let mut fused_ops: Vec<FusedOp> = Vec::new();
    let mut add_fused = |op: FusedOp| -> usize {
        if let Some(pos) = fused_ops.iter().position(|&existing| existing == op) {
            pos
        } else {
            fused_ops.push(op);
            fused_ops.len() - 1
        }
    };
    let mut min_idx = None;
    let mut max_idx = None;
    let mut sum_idx = None;

    for node in &decoded {
        match *node {
            DecodedNode::Scan
            | DecodedNode::TournamentEndpoints
            | DecodedNode::TournamentFlag(_) => {
                if !sort {
                    min_idx.get_or_insert_with(|| add_fused(FusedOp::Min));
                    max_idx.get_or_insert_with(|| add_fused(FusedOp::Max));
                }
            }
            DecodedNode::OrderStatistic(k) if !sort => {
                if k == 0 {
                    min_idx.get_or_insert_with(|| add_fused(FusedOp::Min));
                } else if usize::from(k) + 1 == width {
                    max_idx.get_or_insert_with(|| add_fused(FusedOp::Max));
                }
            }
            DecodedNode::SumClamped => {
                if !small_sort_fused {
                    sum_idx.get_or_insert_with(|| add_fused(FusedOp::Sum));
                }
            }
            DecodedNode::CountAtLeast(k) if k > 0 && !small_sort_fused => {
                add_fused(FusedOp::AtLeast(k));
            }
            _ => {}
        }
    }

    // Track interior ranks that need individual selection (`!sort`).
    let mut individual_ranks: Vec<(usize, u16)> = Vec::new();
    if !sort {
        for (i, node) in decoded.iter().enumerate() {
            if let DecodedNode::OrderStatistic(k) = *node
                && rank::interior(width, k)
            {
                individual_ranks.push((i, k));
            }
        }
    }

    // Track which nodes are referenced as parents of Project nodes.
    let mut is_project_parent = vec![false; decoded.len()];
    for node in &decoded {
        if let DecodedNode::Project { parent, .. } = *node
            && let Some(slot) = is_project_parent.get_mut(parent)
        {
            *slot = true;
        }
    }

    // Compute exact local counts for i32, i64, and v128 groups.
    let wire_base = lane(decoded.len());
    let wire_count = if has_explicit_network || scalar_sort {
        width
    } else {
        0
    };
    let fused_i32_base = wire_base + wire_count;
    let fused_i32_count = fused_ops.len();
    let use_simd_fused = simd && width >= 5 && !fused_ops.is_empty();
    let fused_has_minmax = fused_ops
        .iter()
        .any(|op| matches!(op, FusedOp::Min | FusedOp::Max));
    let use_swar_fused =
        !use_simd_fused && !fused_ops.is_empty() && !fused_has_minmax && width >= 8;
    let scalar_chain_base = fused_i32_base + fused_i32_count;
    let scalar_chain_count =
        if !use_simd_fused && !use_swar_fused && !fused_ops.is_empty() && width >= 16 {
            fused_ops.len() * 4
        } else {
            0
        };
    let i32_locals = scalar_chain_base + scalar_chain_count;

    let use_swar_rank = !simd && !individual_ranks.is_empty();
    let i64_base = i32_locals;
    let i64_fused = if use_swar_fused {
        3 + 2 * fused_ops.len()
    } else {
        0
    };
    let i64_rank = if use_swar_rank { 9 } else { 0 };
    let i64_locals = i64_fused.max(i64_rank);

    let v128_base = i32_locals + i64_locals;
    let sort_vecs = if simd_sort {
        if width <= 8 {
            1
        } else if width <= 16 {
            2
        } else if width <= 32 {
            4
        } else {
            8
        }
    } else {
        0
    };
    let v_scratch = v128_base + sort_vecs;
    let v_sort_scratch = if simd_sort {
        if width <= 16 {
            3
        } else if width <= 32 {
            4
        } else {
            8
        }
    } else {
        0
    };
    let v_fused_scratch = if use_simd_fused {
        fused_simd_vlocals(width, &fused_ops)
    } else {
        0
    };
    let v_rank_scratch = if simd && !individual_ranks.is_empty() {
        if width <= 128 {
            2 * width.div_ceil(16) + 8
        } else if !width.is_multiple_of(16) {
            12
        } else {
            10
        }
    } else {
        0
    };
    let v_erase_scratch = usize::from(simd && width >= 8);
    let v128_locals = sort_vecs
        + v_sort_scratch
            .max(v_fused_scratch)
            .max(v_rank_scratch)
            .max(v_erase_scratch);

    let mut code = Code::function(i32_locals, i64_locals, v128_locals);

    // Phase 1: Fused single-pass reductions. If no later phase reads `input`,
    // zero each loaded chunk in the same pass to overlap loads, ALU, and stores.
    let fuse_erase_in_reduce = !sort && !has_explicit_network && individual_ranks.is_empty();
    let mut zeroed_bytes = 0;
    if use_simd_fused {
        zeroed_bytes = code.reduce_fused_simd(
            width,
            &fused_ops,
            fused_i32_base,
            v_scratch,
            fuse_erase_in_reduce,
        );
    } else if !fused_ops.is_empty() {
        zeroed_bytes = code.reduce_fused_scalar(
            width,
            &fused_ops,
            fused_i32_base,
            scalar_chain_base,
            i64_base,
            fuse_erase_in_reduce,
        );
    }

    // Phase 2: Non-tournament explicit wire networks (non-destructive).
    // Run before scalar_sort so scalar_sort leaves sorted values in wire_base.
    for (i, node) in decoded.iter().enumerate() {
        let dst = lane(i);
        match node {
            DecodedNode::ExplicitEndpoints(steps) => {
                code.network_explicit(width, wire_base, steps, None, dst)?;
            }
            DecodedNode::ExplicitFlag { prefix, threshold } => {
                code.network_explicit(width, wire_base, prefix, Some(*threshold), dst)?;
            }
            _ => {}
        }
    }

    // Phase 3: Shared sorting network (non-destructive).
    if simd_sort {
        code.sort_simd(width, v128_base, v_scratch);
    } else if small_sort_fused {
        // Width <= 4 with sort and no explicit network: load once, compute
        // SumClamped and CountAtLeast directly from the wire locals, then sort.
        code.load_wires(width, wire_base);
        for (i, node) in decoded.iter().enumerate() {
            match *node {
                DecodedNode::SumClamped => {
                    code.get(wire_base);
                    for w in 1..width {
                        code.get(wire_base + w);
                        code.op(I32_ADD);
                    }
                    code.set(lane(i));
                    code.clamp_u16(lane(i));
                }
                DecodedNode::CountAtLeast(k) => {
                    if k == 0 {
                        code.constant(width);
                        code.set(lane(i));
                    } else {
                        for w in 0..width {
                            code.get(wire_base + w);
                            code.constant(k.into());
                            code.op(I32_GE_U);
                            if w > 0 {
                                code.op(I32_ADD);
                            }
                        }
                        code.set(lane(i));
                    }
                }
                _ => {}
            }
        }
        rank::sort_pairs(width, |i, j| code.compare(wire_base + i, wire_base + j));
        for (i, node) in decoded.iter().enumerate() {
            if let DecodedNode::OrderStatistic(k) = *node {
                code.get(wire_base + usize::from(k));
                code.set(lane(i));
            }
        }
    } else if scalar_sort {
        code.load_wires(width, wire_base);
        rank::sort_pairs(width, |i, j| code.compare(wire_base + i, wire_base + j));
        for (i, node) in decoded.iter().enumerate() {
            if let DecodedNode::OrderStatistic(k) = *node {
                code.get(wire_base + usize::from(k));
                code.set(lane(i));
            }
        }
    }

    // Helper to push sorted[k] (from either SIMD sorted vectors or scalar wires).
    let emit_sorted_elem = |code: &mut Code, k: usize| {
        if simd_sort {
            code.get(v128_base + k / 8);
            code.simd(I16X8_EXTRACT_LANE_U);
            code.op((k % 8) as u8);
        } else {
            code.get(wire_base + k);
        }
    };

    // Phase 4: Individual interior OrderStatistic nodes (`!sort`).
    // When SIMD width > 128, the final interior rank executes in place and
    // zeroes `[0..packed_bytes]` as part of its last passes.
    let total_ranks = individual_ranks.len();
    for (idx, &(node_idx, k)) in individual_ranks.iter().enumerate() {
        let dst = lane(node_idx);
        let is_last = idx + 1 == total_ranks;
        if simd {
            if width <= 128 {
                code.rank_simd_reg(width, k, dst, v_scratch);
            } else if is_last {
                zeroed_bytes = code.rank_simd_in_place(width, k, dst, v_scratch);
            } else {
                code.rank_simd_nondestructive(width, k, dst, v_scratch);
            }
        } else {
            code.rank_scalar_swar(width, k, dst, i64_base);
        }
    }

    // Phase 5: Bind node outputs and evaluate Project DAG in topological order.
    let mut obs = Vec::with_capacity(decoded.len());
    for (i, node) in decoded.iter().enumerate() {
        let dst = lane(i);
        let value = match node {
            DecodedNode::Scan | DecodedNode::TournamentEndpoints => {
                if sort {
                    emit_sorted_elem(&mut code, 0);
                    code.set(dst);
                    emit_sorted_elem(&mut code, width - 1);
                    code.set(dst + 1);
                } else {
                    code.get(fused_i32_base + min_idx.ok_or(BAD)?);
                    code.set(dst);
                    code.get(fused_i32_base + max_idx.ok_or(BAD)?);
                    code.set(dst + 1);
                }
                Observation::Extrema
            }
            DecodedNode::TournamentFlag(threshold) => {
                if sort {
                    emit_sorted_elem(&mut code, width - 1);
                    emit_sorted_elem(&mut code, 0);
                } else {
                    code.get(fused_i32_base + max_idx.ok_or(BAD)?);
                    code.get(fused_i32_base + min_idx.ok_or(BAD)?);
                }
                code.op(I32_SUB);
                code.constant((*threshold).into());
                code.op(I32_GE_U);
                code.set(dst);
                Observation::SpreadFlag(*threshold)
            }
            DecodedNode::ExplicitEndpoints(_) => Observation::Extrema,
            DecodedNode::ExplicitFlag { threshold, .. } => Observation::SpreadFlag(*threshold),
            DecodedNode::OrderStatistic(k) => {
                if simd_sort {
                    if *is_project_parent.get(i).unwrap_or(&false) {
                        emit_sorted_elem(&mut code, usize::from(*k));
                        code.set(dst);
                    }
                } else if !sort {
                    if *k == 0 {
                        code.get(fused_i32_base + min_idx.ok_or(BAD)?);
                        code.set(dst);
                    } else if usize::from(*k) + 1 == width {
                        code.get(fused_i32_base + max_idx.ok_or(BAD)?);
                        code.set(dst);
                    }
                }
                Observation::OrderStatistic(*k)
            }
            DecodedNode::SumClamped => {
                if !small_sort_fused {
                    code.get(fused_i32_base + sum_idx.ok_or(BAD)?);
                    code.set(dst);
                }
                Observation::SumClamped
            }
            DecodedNode::CountAtLeast(k) => {
                if !small_sort_fused {
                    if *k == 0 {
                        code.constant(width);
                        code.set(dst);
                    } else {
                        let pos = fused_ops
                            .iter()
                            .position(|&op| op == FusedOp::AtLeast(*k))
                            .ok_or(BAD)?;
                        code.get(fused_i32_base + pos);
                        code.set(dst);
                    }
                }
                Observation::CountAtLeast(*k)
            }
            DecodedNode::Project { parent, projection } => {
                let source = *obs.get(*parent).ok_or(BAD)?;
                let output = projection.output(source).ok_or(BAD)?;
                code.project(lane(*parent), source, *projection, dst);
                output
            }
        };
        obs.push(value);
    }

    // Phase 6: Store outputs (vectorizing contiguous aligned 4-rank runs from SIMD sort).
    let mut slot = 0;
    while slot < plan.outputs.len() {
        if simd_sort
            && let Some(chunk) = plan.outputs.get(slot..slot + 4)
            && let [n0, n1, n2, n3] = *chunk
            && let (
                Some(DecodedNode::OrderStatistic(k0)),
                Some(DecodedNode::OrderStatistic(k1)),
                Some(DecodedNode::OrderStatistic(k2)),
                Some(DecodedNode::OrderStatistic(k3)),
            ) = (
                decoded.get(n0),
                decoded.get(n1),
                decoded.get(n2),
                decoded.get(n3),
            )
            && k0.is_multiple_of(4)
            && u32::from(*k1) == u32::from(*k0) + 1
            && u32::from(*k2) == u32::from(*k0) + 2
            && u32::from(*k3) == u32::from(*k0) + 3
        {
            let vec = v128_base + usize::from(*k0) / 8;
            let extend = if (*k0 / 4) & 1 == 0 {
                I32X4_EXTEND_LOW_I16X8_U
            } else {
                I32X4_EXTEND_HIGH_I16X8_U
            };
            code.constant(0);
            code.get(vec);
            code.simd(extend);
            code.v128_store(2, OUTPUT + slot * 4);
            slot += 4;
            continue;
        }
        let node = *plan.outputs.get(slot).ok_or(BAD)?;
        code.constant(0);
        if simd_sort && let Some(DecodedNode::OrderStatistic(k)) = decoded.get(node) {
            emit_sorted_elem(&mut code, usize::from(*k));
        } else {
            code.get(lane(node));
            if matches!(
                obs.get(node).ok_or(BAD)?,
                Observation::Extrema | Observation::Pair(..)
            ) {
                code.get(lane(node) + 1);
                code.constant(16);
                code.op(I32_SHL);
                code.op(I32_OR);
            }
        }
        code.memory_aligned(I32_STORE, 2, OUTPUT + slot * 4);
        slot += 1;
    }

    // Phase 7: Clear any remaining unzeroed input bytes and return OUTPUT.
    let remaining_words = width - zeroed_bytes / 2;
    if remaining_words > 0 {
        code.erase(
            zeroed_bytes,
            remaining_words,
            (simd && remaining_words >= 8).then_some(v_scratch),
        );
    }
    code.constant(OUTPUT);
    code.op(END);

    // Emit `clear()` to erase both input and output buffers.
    let clear_simd = simd && (width >= 8 || plan.outputs.len() >= 4);
    let mut clear = Code::function(1, 0, usize::from(clear_simd));
    let clear_vz = clear_simd.then_some(1);
    clear.erase(0, width, clear_vz);
    clear.erase(OUTPUT, plan.outputs.len() * 2, clear_vz);
    clear.op(END);

    Ok(module(width, plan.outputs.len(), &code, &clear))
}

fn module(width: usize, slots: usize, run: &Code, clear: &Code) -> Vec<u8> {
    let mut wasm = Code(b"\0asm\x01\0\0\0".to_vec());
    wasm.section(1, &[2, 0x60, 0, 1, I32, 0x60, 0, 0]); // () -> i32, () -> ()
    wasm.section(3, &[2, 0, 1]); // function type indices
    wasm.section(5, &[1, 1, 1, 1]); // one memory, min = max = one page
    let mut globals = Code(vec![4]);
    for n in [width, slots, 0, OUTPUT] {
        globals.0.extend([I32, 0]); // immutable
        globals.constant(n);
        globals.op(END);
    }
    wasm.section(6, &globals.0);
    let mut exports = Code(vec![7]);
    for (name, kind, index) in [
        ("memory", 2, 0),
        ("run", 0, 0),
        ("clear", 0, 1),
        ("width", 3, 0),
        ("slots", 3, 1),
        ("input", 3, 2),
        ("output", 3, 3),
    ] {
        exports.blob(name.as_bytes());
        exports.0.extend([kind, index]);
    }
    wasm.section(7, &exports.0);
    let mut functions = Code(vec![2]);
    functions.blob(&run.0);
    functions.blob(&clear.0);
    wasm.section(10, &functions.0);
    wasm.0
}
