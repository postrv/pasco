use std::{fmt, str::FromStr};

use crate::Values;

// The only instruction puts the smaller value on the lower-numbered wire.
// The parser and the enumerator share this alphabet.
const GATES: [(usize, usize); 6] = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)];
const MAX_STEPS: usize = 6;

/// An untrusted proposal, e.g. `"01 23 02 13"`. Execution is private to the crate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Plan(Vec<(usize, usize)>);

pub(crate) fn parse_gate(token: &str) -> Result<(usize, usize), &'static str> {
    GATES
        .into_iter()
        .find(|&(i, j)| token.as_bytes() == [b'0' + i as u8, b'0' + j as u8])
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
        for (index, (i, j)) in self.0.iter().enumerate() {
            if index > 0 {
                f.write_str(" ")?;
            }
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
        for &(i, j) in &self.0 {
            let layer = 1 + ready[i].max(ready[j]);
            ready[i] = layer;
            ready[j] = layer;
        }
        ready.into_iter().max().unwrap()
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
        for &(i, j) in &self.0 {
            if key(values[i]) > key(values[j]) {
                values.swap(i, j);
            }
        }
        values
    }

    // Enumerate words in base six, shortest first, including the empty program.
    pub(crate) fn cheaper_plans(&self) -> impl Iterator<Item = Self> + use<> {
        (0..self.cost()).flat_map(|len| {
            (0..GATES.len().pow(len as u32)).map(move |mut number| {
                let mut gates = vec![GATES[0]; len];
                for gate in gates.iter_mut().rev() {
                    *gate = GATES[number % GATES.len()];
                    number /= GATES.len();
                }
                Self(gates)
            })
        })
    }
}
