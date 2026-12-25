//! Import-free WebAssembly for the active, checked weight graph.
//!
//! An owner-side kernel receives one batch in its exported, fixed-size
//! `memory`. The immutable i32 globals `width` and `slots` count readings and
//! ordered results. Write `width` little-endian u16s at byte offset `input`
//! (0). `run() -> i32` clears that input and returns `output` (8192).
//! Each result is two little-endian u16s. Extrema and pairs use both lanes.
//! Scalars use the first, booleans are 0 or 1, and unused lanes are zero.
//! Call `clear()` to erase both buffers. All temporary wires are locals.
//!
//! The caller sees every result. Keep the module with the owner. It has no
//! noticeboard, release permit, input weights or imports. Fixed public loop
//! bounds and Wasm selects do not guarantee constant native execution time.

use crate::contract::{CostMode, Observation, Projection, Scalar};
use crate::graph::wire::GraphNode;
use crate::logbook::Session;
use crate::proof::spread::Step;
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

    fn function(locals: usize) -> Self {
        let mut code = Self(vec![1]); // one local declaration group
        code.leb(locals, false);
        code.op(I32);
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

    fn walk(&mut self, words: usize, body: impl FnOnce(&mut Self)) {
        if words == 0 {
            return;
        }
        self.constant(0);
        self.set(CURSOR);
        self.0.extend([0x03, 0x40]); // loop, empty block type
        body(self);
        self.get(CURSOR);
        self.constant(2);
        self.op(ADD);
        self.0.extend([0x22, 0]); // local.tee CURSOR
        self.constant(words * 2);
        self.op(LT);
        self.0.extend([0x0d, 0, END]); // br_if 0
    }

    fn erase(&mut self, offset: usize, words: usize) {
        self.walk(words, |c| {
            c.get(CURSOR);
            c.constant(0);
            c.memory(0x3b, offset); // i32.store16
        });
    }

    fn scan(&mut self, width: usize, update: impl FnOnce(&mut Self)) {
        self.walk(width, |c| {
            c.get(CURSOR);
            c.memory(0x2f, 0); // i32.load16_u
            c.set(READING);
            update(c);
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

    fn extrema(&mut self, width: usize, dst: usize) {
        self.constant(65535);
        self.set(dst);
        self.scan(width, |c| {
            c.choose(dst, READING, LT);
            c.set(dst);
            c.choose(dst + 1, READING, GT);
            c.set(dst + 1);
        });
    }

    fn rank(&mut self, width: usize, rank: u16, dst: usize) {
        // The k-th smallest weight is >= x iff at most k weights lie below x.
        for bit in (0..16).rev() {
            self.get(dst);
            self.constant(1 << bit);
            self.op(OR);
            self.set(CANDIDATE);
            self.constant(0);
            self.set(BELOW);
            self.scan(width, |c| {
                c.get(BELOW);
                c.get(READING);
                c.get(CANDIDATE);
                c.op(LT);
                c.op(ADD);
                c.set(BELOW);
            });
            self.get(CANDIDATE);
            self.get(dst);
            self.get(BELOW);
            self.constant(rank.into());
            self.op(LE);
            self.op(SELECT);
            self.set(dst);
        }
    }

    fn aggregate(&mut self, width: usize, threshold: Option<u16>, dst: usize) {
        self.scan(width, |c| {
            c.get(dst);
            c.get(READING);
            if let Some(k) = threshold {
                c.constant(k.into());
                c.op(GE);
            }
            c.op(ADD);
            c.set(dst);
        });
        if threshold.is_none() {
            // MAX_WIDTH * 65535 fits in i32. One final clamp is equivalent
            // to saturating after each nonnegative addition.
            self.constant(65535);
            self.set(CANDIDATE);
            self.choose(dst, CANDIDATE, LT);
            self.set(dst);
        }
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

    fn network(
        &mut self,
        width: usize,
        base: usize,
        steps: &[Step],
        threshold: Option<u16>,
        dst: usize,
    ) -> Result<(), String> {
        for i in 0..width {
            self.constant(0);
            self.memory(0x2f, 2 * i);
            self.set(base + i);
        }
        for &step in steps {
            match step {
                Step::Compare(i, j) => {
                    // Leave both selected values on the stack until both
                    // original operands have been read for the last time.
                    self.choose(base + i, base + j, LT);
                    self.choose(base + i, base + j, GT);
                    self.set(base + j);
                    self.set(base + i);
                }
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
    let mut code = Code::function(base + if has_network { width } else { 0 });
    let mut obs = Vec::with_capacity(plan.nodes.len());
    for (i, node) in plan.nodes.iter().enumerate() {
        let dst = lane(i);
        let value = match node {
            GraphNode::Scan => {
                code.extrema(width, dst);
                Observation::Extrema
            }
            GraphNode::OrderStatistic(k) => {
                code.rank(width, *k, dst);
                Observation::OrderStatistic(*k)
            }
            GraphNode::SumClamped => {
                code.aggregate(width, None, dst);
                Observation::SumClamped
            }
            GraphNode::CountAtLeast(k) => {
                code.aggregate(width, Some(*k), dst);
                Observation::CountAtLeast(*k)
            }
            GraphNode::Project { parent, projection } => {
                let source = *obs.get(*parent).ok_or(BAD)?;
                let output = projection.output(source).ok_or(BAD)?;
                code.project(lane(*parent), source, *projection, dst);
                output
            }
            GraphNode::Endpoints { program, .. } => {
                code.network(width, base, program, None, dst)?;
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
                code.network(width, base, prefix, Some(flag.threshold()), dst)?;
                Observation::SpreadFlag(flag.threshold())
            }
        };
        obs.push(value);
    }
    for (slot, &node) in plan.outputs.iter().enumerate() {
        for field in 0..2 {
            code.constant(0);
            code.get(lane(node) + field);
            code.memory(0x3b, OUTPUT + slot * 4 + field * 2);
        }
    }
    code.erase(0, width);
    code.constant(OUTPUT);
    code.op(END);
    let mut clear = Code::function(1);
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
