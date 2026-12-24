use std::{fmt, str::FromStr};

use crate::Values;

// The parser and enumerator share a closed alphabet. Every gate selects
// exactly two distinct wires, even when passed an array of mutable borrows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Gate {
    G01,
    G02,
    G03,
    G12,
    G13,
    G23,
}

impl Gate {
    pub(crate) fn pair<T>(self, [a, b, c, d]: [T; 4]) -> [T; 2] {
        match self {
            Self::G01 => [a, b],
            Self::G02 => [a, c],
            Self::G03 => [a, d],
            Self::G12 => [b, c],
            Self::G13 => [b, d],
            Self::G23 => [c, d],
        }
    }
}

use Gate::*;
const GATES: [Gate; 6] = [G01, G02, G03, G12, G13, G23];
const MAX_STEPS: usize = 6;

/// An untrusted proposal, e.g. `"01 23 02 13"`. Execution is private to the crate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan(Vec<Gate>);

pub(crate) fn parse_gate(token: &str) -> Result<Gate, &'static str> {
    GATES
        .into_iter()
        .find(|gate| token.as_bytes() == gate.pair(*b"0123"))
        .ok_or("expected a comparison such as 01, 02, 03, 12, 13 or 23")
}

impl FromStr for Plan {
    type Err = &'static str;

    fn from_str(source: &str) -> Result<Self, Self::Err> {
        if source.len() > 64 {
            return Err("a proposal can contain at most 64 bytes");
        }
        let mut gates = Vec::new();
        for token in source.split_ascii_whitespace() {
            if gates.len() == MAX_STEPS {
                return Err("a proposal can contain at most six comparisons");
            }
            gates.push(parse_gate(token)?);
        }
        Ok(Self(gates))
    }
}

impl fmt::Display for Plan {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (index, gate) in self.0.iter().enumerate() {
            if index > 0 {
                f.write_str(" ")?;
            }
            let [i, j] = gate.pair([0, 1, 2, 3]);
            write!(f, "{i}{j}")?;
        }
        Ok(())
    }
}

impl Plan {
    pub fn cost(&self) -> usize {
        self.0.len()
    }

    /// Earliest parallel schedule preserving the order of gates on each wire.
    pub fn depth(&self) -> usize {
        let mut ready = [0; 4];
        for gate in &self.0 {
            let [a, b] = gate.pair(ready.each_mut());
            let layer = 1 + (*a).max(*b);
            *a = layer;
            *b = layer;
        }
        ready.into_iter().fold(0, usize::max)
    }

    // Use exactly the same interpreter during verification and execution.
    pub(crate) fn evaluate(&self, values: Values) -> Values {
        self.evaluate_by(values, |kg| kg)
    }

    // The host supplies the key. Equal weights keep their current positions.
    pub(crate) fn evaluate_by<T: Copy>(
        &self,
        mut values: [T; 4],
        key: impl Fn(T) -> u16,
    ) -> [T; 4] {
        for gate in &self.0 {
            let [a, b] = gate.pair(values.each_mut());
            if key(*a) > key(*b) {
                std::mem::swap(a, b);
            }
        }
        values
    }

    // Enumerate words in base six, shortest first, including the empty program.
    pub(crate) fn cheaper_plans(&self) -> impl Iterator<Item = Self> + use<> {
        (0..self.cost()).flat_map(|len| {
            (0..GATES.len().pow(len as u32)).filter_map(move |mut number| {
                let mut gates = vec![G01; len];
                for gate in gates.iter_mut().rev() {
                    *gate = *GATES.get(number % GATES.len())?;
                    number /= GATES.len();
                }
                Some(Self(gates))
            })
        })
    }
}
