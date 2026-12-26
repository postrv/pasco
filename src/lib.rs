//! A closed language of comparison networks. Only the host selects a contract,
//! supplies execution fuel, or handles a result with external consequences.
//!
//! ```
//! use pasco::{Extrema4, Fuel, Sort4, Verified, optimize, verify};
//!
//! let plan = "01 12 23 01 12 01".parse().unwrap();
//! let sort = verify::<Sort4>(&plan).unwrap();
//! let endpoints: Verified<Extrema4> = sort.into();
//! let cheaper = optimize(endpoints, 500).best;
//! let mut fuel = Fuel::new(4);
//! assert_eq!(cheaper.run([42, 65, 48, 57], &mut fuel), Ok((42, 65)));
//! ```

#![cfg_attr(
    not(test),
    deny(
        clippy::indexing_slicing,
        clippy::unwrap_used,
        clippy::expect_used,
        clippy::panic
    )
)]

pub mod contract;
pub mod decision;
pub mod diff;
pub mod digest;
pub mod evolution;
pub mod farm;
pub mod frontend;
pub mod graph;
pub mod logbook;
pub mod memory;
mod orders;
mod plan;
pub mod proof;
pub mod protocol;
mod search;
pub mod selection;
pub mod selection_protocol;
/// Signalbook is Pasco’s standard theory of observations and projections.
pub mod signalbook {
    pub use crate::contract::{Observation, Projection, Scalar, Value};
    pub use crate::tags::{Flock, MinSheepCanonical, MinSheepIndependent, RuntimeFlock};
}

pub mod spread;
pub mod tags;
mod theory;
pub mod wasm;

pub use memory::Arena;
pub use plan::Plan;
pub use search::{Search, optimize};
pub use theory::{Counterexample, Extrema4, Fuel, OutOfFuel, Sort4, Theory, Verified, verify};

pub type Values = [u16; 4];
