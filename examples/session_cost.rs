//! Compare reusing a bound batch with processing a new one on the public API.
//! Run with `cargo run --release --example session_cost`. No disk or board I/O.
use pasco::farm::{BoardId, Noticeboard, OwnerKey, RuntimeBatch};
use pasco::frontend::{CompiledService, HostGrant, compile};
use pasco::graph::proposer::{Strategy, propose_width};
use pasco::logbook::Session;
use pasco::proof::VerifyFuel;
use pasco::{Arena, Fuel};
use std::{hint::black_box, time::Instant};

fn median_ns(n: usize, mut run: impl FnMut()) -> f64 {
    for _ in 0..100 {
        run();
    }
    let mut samples = [0.0; 7];
    for sample in &mut samples {
        let start = Instant::now();
        for _ in 0..n {
            run();
        }
        *sample = start.elapsed().as_secs_f64() * 1e9 / n as f64;
    }
    samples.sort_by(f64::total_cmp);
    samples[3]
}

fn open<'a>(
    source: &CompiledService,
    board: &BoardId,
    input: &'a RuntimeBatch,
    owner: &OwnerKey,
    history: Option<&[u8]>,
) -> Session<'a> {
    Session::open(
        source,
        input,
        HostGrant {
            owner,
            board: Some(board),
            max_fuel: 46,
            max_verify: 2000,
        },
        history,
    )
    .unwrap()
}

fn main() {
    let source = compile(include_str!("farm.pasco")).unwrap();
    let mut arena = Arena::try_new(source.width()).unwrap();
    let yard = Noticeboard::default();
    let board = yard.id();
    let weights = [
        52, 61, 48, 55, 63, 50, 57, 60, 49, 54, 58, 51, 56, 62, 53, 59,
    ];
    let (input, owner) = RuntimeBatch::owned(weights.to_vec(), yard.disclosure()).unwrap();
    let mut evolved = open(&source, &board, &input, &owner, None);
    for strategy in [Strategy::Bypass, Strategy::Endpoints] {
        let service = evolved.service();
        let plan = propose_width(source.width(), &service.plan().unwrap(), strategy)
            .unwrap()
            .unwrap();
        let frame = plan.encode_width(source.width(), service.head()).unwrap();
        evolved
            .try_upgrade(&mut VerifyFuel::new(2000), &frame)
            .unwrap();
    }
    let saved = evolved.encode().unwrap();
    for history in [None, Some(saved.as_slice())] {
        let session = open(&source, &board, &input, &owner, history);
        let bound = median_ns(500_000, || {
            black_box(
                black_box(session.service())
                    .execute_in(&mut arena, &mut Fuel::new(46))
                    .unwrap(),
            );
        });
        let fresh = median_ns(10_000, || {
            let (input, owner) =
                RuntimeBatch::owned(black_box(weights).to_vec(), yard.disclosure()).unwrap();
            let session = open(&source, &board, &input, &owner, history);
            black_box(
                black_box(session.service())
                    .execute_in(&mut arena, &mut Fuel::new(46))
                    .unwrap(),
            );
        });
        println!(
            "r{}   bound {bound:.1} ns   fresh incl. open {fresh:.1} ns",
            session.service().head().revision
        );
    }
}
