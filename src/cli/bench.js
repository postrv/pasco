// Only compiled modules and a synthetic batch enter this process.
const bytes = require("node:fs").readFileSync(0);
let at = 0;
function load() {
    const end = at + 4 + bytes.readUInt32LE(at);
    const module = new WebAssembly.Module(bytes.subarray(at + 4, end));
    at = end;
    return new WebAssembly.Instance(module).exports;
}
const kernels = [load(), load()];
const split = at + 2 * kernels[0].width.value;
const input = bytes.subarray(at, split);
const expected = bytes.subarray(split);
function prepare({memory, run, clear, output, slots}) {
    const data = Buffer.from(memory.buffer);
    const out = data.subarray(output.value, output.value + 4 * slots.value);
    data.set(input);
    if (run() !== output.value || !out.equals(expected)) throw Error("Wasm output mismatch");
    clear();
    return {data, out, run, clear};
}
const [k0, k1] = kernels.map(prepare);
// Keep distinct function literals so V8 does not share one polymorphic Wasm
// call site between anchor and active.
const loops = [
    function timeAnchor(n) {
        const {data, out, run, clear} = k0;
        const start = process.hrtime.bigint();
        for (let i = 0; i < n; i++) {
            data.set(input);
            run();
        }
        const elapsed = process.hrtime.bigint() - start;
        if (!out.equals(expected)) throw Error("Wasm output changed");
        clear();
        return Math.max(1, Number(elapsed)) / n;
    },
    function timeActive(n) {
        const {data, out, run, clear} = k1;
        const start = process.hrtime.bigint();
        for (let i = 0; i < n; i++) {
            data.set(input);
            run();
        }
        const elapsed = process.hrtime.bigint() - start;
        if (!out.equals(expected)) throw Error("Wasm output changed");
        clear();
        return Math.max(1, Number(elapsed)) / n;
    },
];
const n = Number(process.argv[1]);
const warmup = Math.min(Math.max(n, 256), 4096);
const samples = [[], []];
for (const loop of loops) loop(warmup);
for (let round = 0; round < 7; round++) {
    for (const i of [round % 2, 1 - round % 2]) samples[i].push(loops[i](n));
}
for (const [i, label] of ["anchor", "active"].entries()) {
    const ns = samples[i].sort((a, b) => a - b)[3];
    console.log(`Wasm ${label}  ${ns.toFixed(2)} ns/batch  ${(1000/ns).toFixed(3)} million batches/s`);
}
