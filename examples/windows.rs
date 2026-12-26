//! A synchronous Rust collector with one owner-approved destination.
//! Try `cargo run --release --example windows`, or append `-- --bench`.
use pasco::Fuel;
use pasco::decision::Decision;
use pasco::decision::runtime::{
    MemoryLedger, PreparedService, ShadowGate, WindowError, WindowGrant, WindowId,
};
use std::{error::Error, hint::black_box, time::Instant};

const LAW: &str = include_str!("latency.law.pasco");
const IMPL: &str = include_str!("latency.impl.pasco");
const SINK: u64 = 17;

fn grant(approved: &Decision, windows: u64) -> WindowGrant {
    WindowGrant {
        contract_id: approved.contract_id(),
        recipient: "release".into(),
        sink_id: SINK,
        epoch: 1,
        first_tick: 0,
        max_windows: windows,
        max_fuel: 3232,
        max_verify: 2000,
    }
}

fn id(i: u64) -> WindowId {
    WindowId {
        epoch: 1,
        start: 100 * i,
        tick: 10 * i,
    }
}

fn window(slow: usize) -> [u32; 100] {
    std::array::from_fn(|i| if i < slow { 201 } else { 200 })
}

fn main() -> Result<(), Box<dyn Error>> {
    match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [] => (),
        [flag] if flag == "--bench" => return benchmark(),
        _ => return Err("Usage: cargo run --example windows [-- --bench]".into()),
    }
    // The host independently owns LAW. IMPL could come from an agent.
    let approved = Decision::compile(LAW)?;
    let candidate = approved.with_impl(IMPL).map_err(|r| r.message)?;
    let service = PreparedService::new(candidate, grant(&approved, 3))?;

    // Owner-side shadow comparison. The old code incorrectly alerts on five.
    let mut shadow =
        ShadowGate::new_u32(&service, |xs| xs.iter().filter(|&&x| x > 200).count() >= 5)?;
    let windows = [window(4), window(5), window(6)];
    for xs in &windows {
        shadow.observe(xs, &mut Fuel::new(service.work()))?;
    }
    println!(
        "Owner-only shadow run   {} disagreement in {} windows",
        shadow.disagreements(),
        shadow.observed()
    );
    assert_eq!(shadow.disagreements(), 1);

    // Separate synthetic demonstration of release. In a real migration,
    // investigate any mismatch before enabling delivery.
    let mut ledger = MemoryLedger::default();
    for (i, xs) in windows.iter().enumerate() {
        let permit = service.permit(&mut ledger, SINK, id(i as u64))?;
        let output = service.run_window_u32(xs, &mut Fuel::new(service.work()), permit)?;
        let breach = output.values().next().ok_or("Missing release bit")?;
        println!("Window {i}   authorized breach bit = {breach}");
        assert_eq!(breach, i == 2);
    }
    let again = service.permit(&mut ledger, SINK, id(2))?;
    assert_eq!(
        service
            .run_window_u32(&windows[2], &mut Fuel::new(service.work()), again)
            .err(),
        Some(WindowError::Overlap)
    );
    println!("Repeated window refused");
    Ok(())
}

fn benchmark() -> Result<(), Box<dyn Error>> {
    const RUNS: u64 = 100_000;
    // This synthetic benchmark has its own explicitly approved allowance.
    // One ledger per service covers all warmup and timed calls without resets.
    let text = LAW.replace("budget 3", "budget 1000000");
    let approved = Decision::compile(&text)?;
    let candidate = approved.with_impl(IMPL).map_err(|r| r.message)?;
    let inputs = [window(5), window(6)];
    for (label, plan) in [("rank", approved.clone()), ("count", candidate)] {
        let service = PreparedService::new(plan, grant(&approved, 1_000_000))?;
        let mut ledger = MemoryLedger::default();
        let mut i = 0u64;
        let mut run = || -> Result<(), WindowError> {
            let service = black_box(&service);
            let permit = service.permit(&mut ledger, SINK, id(i))?;
            let released = service.run_window_u32(
                black_box(&inputs[(i & 1) as usize]),
                &mut Fuel::new(service.work()),
                permit,
            )?;
            let _ = black_box(released);
            i += 1;
            Ok(())
        };
        for _ in 0..1000 {
            run()?;
        }
        let mut times = [0.; 7];
        for ns in &mut times {
            let start = Instant::now();
            for _ in 0..RUNS {
                run()?;
            }
            *ns = start.elapsed().as_secs_f64() * 1e9 / RUNS as f64;
        }
        times.sort_by(f64::total_cmp);
        println!(
            "Prepared u32 {label}   {} fuel   {:.1} ns/window   median of 7 × {RUNS}",
            service.work(),
            times[3]
        );
    }
    Ok(())
}
