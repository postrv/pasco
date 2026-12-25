//! Import-free WebAssembly for the active, checked weight graph.
//!
//! An owner-side kernel receives one batch in its exported, fixed-size
//! `memory`. The immutable i32 globals `width` and `slots` count readings and
//! ordered results. Write `width` little-endian u16s at byte offset `input`
//! (0). `run() -> i32` clears that input and returns `output` (8192).
//! Each result is two little-endian u16s. Extrema and pairs use both lanes.
//! Scalars use the first, booleans are 0 or 1, and unused lanes are zero.
//! Call `clear()` to erase both buffers. All temporary wires are locals.
//! [emit] uses Wasm SIMD for eight or more readings. [emit_scalar] targets
//! engines without SIMD. Both entry points use the same memory layout.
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

// Local 0 is a byte cursor. A scan uses three further temporary registers.
// Every node owns two fresh, zero-initialized locals, followed by the wires
// reused across compare-swap networks.
const CURSOR: usize = 0;
const READING: usize = 1;
const CANDIDATE: usize = 2;
const BELOW: usize = 3;
fn lane(node: usize) -> usize {
    4 + 2 * node
}

const END: u8 = 0x0b;
const SELECT: u8 = 0x1b;
const I32: u8 = 0x7f;
const LT: u8 = 0x49; // All comparisons and division are unsigned.
const GT: u8 = 0x4b;
const LE: u8 = 0x4d;
const GE: u8 = 0x4f;
const ADD: u8 = 0x6a;
const SUB: u8 = 0x6b;
const OR: u8 = 0x72;

const UNROLL: usize = 4;
const VECTOR_INPUT: usize = 2 * UNROLL; // up to two reductions per chunk

// Predicate reductions compare with the value in CANDIDATE. Min and Max
// share the input loads in one pass, both in scalar and vector code.
#[derive(Clone, Copy)]
enum Reduce {
    Min,
    Max,
    Below,
    AtLeast,
    Sum,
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

    fn blob(&mut self, bytes: &[u8]) {
        self.leb(bytes.len(), false);
        self.0.extend_from_slice(bytes);
    }

    fn section(&mut self, id: u8, data: &[u8]) {
        self.op(id);
        self.blob(data);
    }

    fn function(locals: usize, simd: bool) -> Self {
        let mut code = Self(vec![if simd { 2 } else { 1 }]);
        code.leb(locals, false);
        code.op(I32);
        if simd {
            code.leb(VECTOR_INPUT + 1, false);
            code.op(0x7b); // v128 accumulators and one input
        }
        code
    }

    fn constant(&mut self, n: usize) {
        self.op(0x41);
        self.leb(n, true);
    }

    fn get(&mut self, local: usize) {
        self.op(0x20);
        self.leb(local, false);
    }

    fn set(&mut self, local: usize) {
        self.op(0x21);
        self.leb(local, false);
    }

    fn memory(&mut self, op: u8, offset: usize) {
        self.op(op);
        self.op(1); // 2-byte alignment
        self.leb(offset, false);
    }

    // Iterate over complete, fixed-size chunks. Small ranges get straight-line
    // code. The body consumes an address from the stack plus a static offset.
    fn walk(&mut self, bytes: usize, stride: usize, body: impl Fn(&mut Self, usize)) {
        let mut end = 0;
        if bytes > 16 * stride {
            let step = UNROLL * stride;
            end = bytes / step * step;
            self.constant(0);
            self.set(CURSOR);
            self.0.extend([0x03, 0x40]); // loop, empty block type
            for pos in (0..step).step_by(stride) {
                self.get(CURSOR);
                body(self, pos);
            }
            self.get(CURSOR);
            self.constant(step);
            self.op(ADD);
            self.0.extend([0x22, 0]); // local.tee CURSOR
            self.constant(end);
            self.op(LT);
            self.0.extend([0x0d, 0, END]); // br_if 0
        }
        for pos in (end..bytes).step_by(stride) {
            self.constant(0);
            body(self, pos);
        }
    }

    fn erase(&mut self, offset: usize, words: usize) {
        // Clear only the advertised range, including any partial last chunk.
        let full = words / 4 * 8;
        self.walk(full, 8, |c, pos| {
            c.0.extend([0x42, 0]); // i64.const 0
            c.memory(0x37, offset + pos); // i64.store
        });
        self.walk(words * 2 - full, 2, |c, pos| {
            c.constant(0);
            c.memory(0x3b, offset + full + pos); // i32.store16
        });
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
        self.choose(a, b, LT);
        self.choose(a, b, GT);
        self.set(b);
        self.set(a);
    }

    fn simd(&mut self, opcode: usize) {
        self.op(0xfd);
        self.leb(opcode, false);
    }

    fn reduce_vectors(&mut self, width: usize, dst: usize, v: usize, ops: &[Reduce]) -> usize {
        use Reduce::*;
        // Reduce eight columns independently, then combine them with
        // rotations by 4, 2 and 1 lanes. Unsigned saturated addition is
        // associative. All counts fit in u16 since MAX_WIDTH is 4096.
        let combine = |op| match op {
            Min => 0x97,                   // i16x8.min_u
            Max => 0x99,                   // i16x8.max_u
            Sum | Below | AtLeast => 0x90, // i16x8.add_sat_u
        };
        let full = width / 8 * 16;
        // Give each unrolled load an independent accumulator for long
        // inputs. A single chain saves setup and merging on short batches.
        let chains = if full >= 256 { UNROLL } else { 1 };
        for (i, op) in ops.iter().enumerate() {
            for chain in 0..chains {
                self.constant(if matches!(op, Min) { 65535 } else { 0 });
                self.simd(0x10); // i16x8.splat
                self.set(v + i * chains + chain);
            }
        }
        self.walk(full, 16, |c, pos| {
            c.simd(0); // v128.load
            c.op(4);
            c.leb(pos, false);
            c.set(v + VECTOR_INPUT);
            for (i, &op) in ops.iter().enumerate() {
                let acc = v + i * chains + (pos / 16) % chains;
                c.get(acc);
                c.get(v + VECTOR_INPUT);
                if matches!(op, Below | AtLeast) {
                    c.get(CANDIDATE);
                    c.simd(0x10);
                    c.simd(if matches!(op, Below) { 0x30 } else { 0x36 }); // lt_u / ge_u
                    c.simd(0x91); // i16x8.sub: a true mask is -1
                } else {
                    c.simd(combine(op));
                }
                c.set(acc);
            }
        });
        for (i, &op) in ops.iter().enumerate() {
            let lane = v + i * chains;
            for next in 1..chains {
                self.get(lane);
                self.get(lane + next);
                self.simd(combine(op));
                self.set(lane);
            }
            for offset in [8, 4, 2] {
                self.get(lane);
                self.get(lane);
                self.get(lane);
                self.simd(0x0d); // i8x16.shuffle
                self.0.extend(offset..offset + 16);
                self.simd(combine(op));
                self.set(lane);
            }
            self.get(lane);
            self.simd(0x19); // i16x8.extract_lane_u
            self.op(0);
            self.set(dst + i);
        }
        full
    }

    fn reduce(&mut self, width: usize, dst: usize, vector: Option<usize>, ops: &[Reduce]) {
        use Reduce::*;
        let folded = if let Some(v) = vector {
            self.reduce_vectors(width, dst, v, ops)
        } else {
            for (i, op) in ops.iter().enumerate() {
                self.constant(if matches!(op, Min) { 65535 } else { 0 });
                self.set(dst + i);
            }
            0
        };
        self.walk(2 * width - folded, 2, |c, pos| {
            c.memory(0x2f, folded + pos); // i32.load16_u
            c.set(READING);
            for (i, &op) in ops.iter().enumerate() {
                match op {
                    Min => c.choose(dst + i, READING, LT),
                    Max => c.choose(dst + i, READING, GT),
                    Sum | Below | AtLeast => {
                        c.get(dst + i);
                        c.get(READING);
                        if !matches!(op, Sum) {
                            c.get(CANDIDATE);
                            c.op(if matches!(op, Below) { LT } else { GE });
                        }
                        c.op(ADD);
                    }
                }
                c.set(dst + i);
            }
        });
        if matches!(ops, [Sum]) && folded < 2 * width {
            // MAX_WIDTH * 65535 fits in i32. Clamp the scalar contribution.
            self.constant(65535);
            self.set(CANDIDATE);
            self.choose(dst, CANDIDATE, LT);
            self.set(dst);
        }
    }

    fn rank(&mut self, width: usize, rank: u16, dst: usize, vector: Option<usize>) {
        // The k-th smallest weight is >= x iff at most k weights lie below x.
        // Use the unused upper lane as the public bit mask, ending at zero.
        self.constant(1 << 15);
        self.set(dst + 1);
        self.0.extend([0x03, 0x40]);
        self.get(dst);
        self.get(dst + 1);
        self.op(OR);
        self.set(CANDIDATE);
        self.reduce(width, BELOW, vector, &[Reduce::Below]);
        self.get(CANDIDATE);
        self.get(dst);
        self.get(BELOW);
        self.constant(rank.into());
        self.op(LE);
        self.op(SELECT);
        self.set(dst);
        self.get(dst + 1);
        self.constant(1);
        self.op(0x76); // i32.shr_u
        self.op(0x22); // local.tee
        self.leb(dst + 1, false);
        self.0.extend([0x0d, 0, END]);
    }

    fn hit(&mut self, a: usize, b: usize, k: u16, dst: usize) {
        // Pair-coverage certificates need not order the two wires.
        self.get(dst);
        self.choose(a, b, GT);
        self.choose(a, b, LT);
        self.op(SUB);
        self.constant(k.into());
        self.op(GE);
        self.op(OR);
        self.set(dst);
    }

    fn load_wires(&mut self, width: usize, base: usize) {
        for i in 0..width {
            self.constant(0);
            self.memory(0x2f, 2 * i);
            self.set(base + i);
        }
    }

    fn network(
        &mut self,
        width: usize,
        base: usize,
        steps: &[Step],
        threshold: Option<u16>,
        dst: usize,
        vector: Option<usize>,
    ) -> Result<(), String> {
        // Only reassociate a recognized comparison-only tournament. Its
        // implicit final flag test, if present, uses the exact two extrema.
        if vector.is_some() && is_tournament(width, steps) {
            self.reduce(width, dst, vector, &[Reduce::Min, Reduce::Max]);
            if let Some(k) = threshold {
                self.scalar(dst, Scalar::Diff);
                self.constant(k.into());
                self.op(GE);
                self.set(dst);
            }
            return Ok(());
        }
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
                self.op(SUB);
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
                self.op(GE);
            }
            Bucket(width) => {
                gap(self);
                self.constant(width.into());
                self.op(0x6e); // i32.div_u
            }
            Not => {
                self.get(src);
                self.op(0x45); // i32.eqz
            }
            And { at_least, below } => {
                gap(self);
                self.constant(at_least.into());
                self.op(GE);
                gap(self);
                self.constant(below.into());
                self.op(LT);
                self.op(0x71); // i32.and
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
    let base = lane(plan.nodes.len());
    let has_network = plan
        .nodes
        .iter()
        .any(|node| matches!(node, GraphNode::Endpoints { .. } | GraphNode::Flag { .. }));
    let interior_ranks = plan
        .nodes
        .iter()
        .filter(|node| {
            matches!(node,
                GraphNode::OrderStatistic(k) if rank::interior(width, *k)
            )
        })
        .count();
    let sort = rank::use_network(width, interior_ranks);
    let locals = base + if has_network || sort { width } else { 0 };
    let vector = (simd && width >= 8).then_some(locals);
    let mut code = Code::function(locals, vector.is_some());

    if sort {
        // Compute every requested rank once, before other kernels reuse the
        // wire scratch. The fixed network is independent of the readings.
        code.load_wires(width, base);
        rank::sort_pairs(width, |i, j| code.compare(base + i, base + j));
        for (i, node) in plan.nodes.iter().enumerate() {
            if let GraphNode::OrderStatistic(k) = node {
                code.get(base + usize::from(*k));
                code.set(lane(i));
            }
        }
    }
    let mut obs = Vec::with_capacity(plan.nodes.len());
    for (i, node) in plan.nodes.iter().enumerate() {
        let dst = lane(i);
        let value = match node {
            GraphNode::Scan => {
                code.reduce(width, dst, vector, &[Reduce::Min, Reduce::Max]);
                Observation::Extrema
            }
            GraphNode::OrderStatistic(k) => {
                if !sort {
                    if *k == 0 {
                        code.reduce(width, dst, vector, &[Reduce::Min]);
                    } else if usize::from(*k) + 1 == width {
                        code.reduce(width, dst, vector, &[Reduce::Max]);
                    } else {
                        code.rank(width, *k, dst, vector);
                    }
                }
                Observation::OrderStatistic(*k)
            }
            GraphNode::SumClamped => {
                code.reduce(width, dst, vector, &[Reduce::Sum]);
                Observation::SumClamped
            }
            GraphNode::CountAtLeast(k) => {
                code.constant((*k).into());
                code.set(CANDIDATE);
                code.reduce(width, dst, vector, &[Reduce::AtLeast]);
                Observation::CountAtLeast(*k)
            }
            GraphNode::Project { parent, projection } => {
                let source = *obs.get(*parent).ok_or(BAD)?;
                let output = projection.output(source).ok_or(BAD)?;
                code.project(lane(*parent), source, *projection, dst);
                output
            }
            GraphNode::Endpoints { program, .. } => {
                code.network(width, base, program, None, dst, vector)?;
                Observation::Extrema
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
                code.network(width, base, prefix, Some(flag.threshold()), dst, vector)?;
                Observation::SpreadFlag(flag.threshold())
            }
        };
        obs.push(value);
    }
    for (slot, &node) in plan.outputs.iter().enumerate() {
        // Each 16-bit scalar is already zero extended. Store the complete
        // output word so the unused lane can't retain an earlier result.
        code.constant(0);
        code.get(lane(node));
        if matches!(
            obs.get(node).ok_or(BAD)?,
            Observation::Extrema | Observation::Pair(..)
        ) {
            code.get(lane(node) + 1);
            code.constant(16);
            code.op(0x74); // i32.shl
            code.op(OR);
        }
        code.memory(0x36, OUTPUT + slot * 4); // i32.store
    }
    code.erase(0, width);
    code.constant(OUTPUT);
    code.op(END);
    let mut clear = Code::function(1, false);
    clear.erase(0, width);
    clear.erase(OUTPUT, plan.outputs.len() * 2);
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
