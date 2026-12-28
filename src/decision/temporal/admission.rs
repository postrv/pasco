use super::{Action, Choice, Signal, TemporalMonitor};
use crate::decision::parser;
use crate::digest::{Digest, Hasher};
use std::fmt;

/// Host bounds on the closure check. Source size and program shape have
/// separate parser caps. Scratch bytes cover visited marks, the BFS queue
/// (including predecessor links), and a possible witness, excluding allocators.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub states: usize,
    pub edges: usize,
    pub scratch_bytes: usize,
    pub witness_ticks: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            states: 64 * 256,
            edges: 3 * 64 * 256,
            scratch_bytes: 1024 * 1024,
            witness_ticks: 256,
        }
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Usage {
    pub states: usize,
    pub edges: usize,
    pub scratch_bytes: usize,
    pub witness_ticks: usize,
}

/// The prefix consists of owner-permitted holds. Only the final action
/// belongs to the candidate. This distinction matters for hot swaps.
#[derive(Debug)]
pub struct Violation {
    pub signals: Vec<Signal>,
    pub node: String,
    pub remaining: u8,
    pub proposed: Action,
    mask: u8,
}

impl Violation {
    pub fn allowed(&self) -> impl Iterator<Item = Action> + '_ {
        Action::ALL.into_iter().filter(|a| self.mask & a.bit() != 0)
    }
}

#[derive(Debug)]
pub enum AdmissionError {
    Invalid(String),
    Unknown { resource: &'static str, used: Usage },
    Unsafe { witness: Violation, used: Usage },
}

impl fmt::Display for AdmissionError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Invalid(s) => f.write_str(s),
            Self::Unknown { resource, .. } => write!(f, "unknown, exhausted monitor {resource}"),
            Self::Unsafe { witness: w, .. } => {
                write!(f, "unsafe after")?;
                for signal in &w.signals {
                    write!(f, " {}", signal.name())?;
                }
                write!(
                    f,
                    " (state {}, {} holds left), proposed {}, allowed",
                    w.node,
                    w.remaining,
                    w.proposed.name()
                )?;
                for a in w.allowed() {
                    write!(f, " {}", a.name())?;
                }
                Ok(())
            }
        }
    }
}
impl std::error::Error for AdmissionError {}

/// A checked action table. Only admission constructs one. The runtime
/// checks its monitor binding again before consuming a sample.
#[derive(Debug)]
pub struct Controller {
    pub(super) monitor: Digest,
    pub(super) choices: Vec<[Choice; 3]>,
    id: Digest,
    used: Usage,
}

impl Controller {
    pub fn id(&self) -> Digest {
        self.id
    }
    pub fn usage(&self) -> Usage {
        self.used
    }

    pub(super) fn choose(&self, node: u8, remaining: u8, signal: Signal) -> Option<Action> {
        let c = self.choices.get(usize::from(node))?.get(signal as usize)?;
        Some(if remaining == 0 {
            c.deadline
        } else {
            c.regular
        })
    }
}

#[derive(Clone, Copy)]
struct Row {
    node: u8,
    remaining: u8,
    parent: Option<(usize, Signal)>,
}

impl Row {
    fn index(self, nodes: usize) -> usize {
        usize::from(self.remaining) * nodes + usize::from(self.node)
    }
}

impl TemporalMonitor {
    /// Check every action at every state reachable by *any* legal sequence
    /// of holds. Enqueue in signal order for a deterministic shortest prefix.
    pub fn admit(&self, source: &str, limits: Limits) -> Result<Controller, AdmissionError> {
        let choices = parser::strategy(source, &self.spec).map_err(AdmissionError::Invalid)?;
        let mut hash = Hasher::new();
        hash.update(b"Pasco temporal controller v1\0");
        hash.update(self.id.as_bytes());
        for row in &choices {
            for choice in row {
                hash.update(&[choice.regular as u8, choice.deadline as u8]);
            }
        }
        let mut controller = Controller {
            monitor: self.id,
            choices,
            id: hash.finalize(),
            used: Usage::default(),
        };
        let mut used = Usage::default();
        let unknown = |resource, used| AdmissionError::Unknown { resource, used };
        let invalid = || AdmissionError::Invalid("incomplete monitor table".into());
        let nodes = self.spec.nodes.len();
        let horizon = usize::from(self.holds()) + 1;
        let total = horizon * nodes;
        let capacity = limits
            .states
            .min(total)
            .min(limits.scratch_bytes.saturating_sub(total) / size_of::<Row>());
        if capacity == 0 {
            return Err(unknown(
                if limits.states == 0 {
                    "states"
                } else {
                    "scratch bytes"
                },
                used,
            ));
        }
        used.scratch_bytes = total + capacity * size_of::<Row>();
        let root = Row {
            node: self.spec.initial,
            remaining: self.holds(),
            parent: None,
        };
        let mut queue = Vec::with_capacity(capacity);
        let mut seen = vec![0u8; total];
        *seen.get_mut(root.index(nodes)).ok_or_else(invalid)? = 1;
        queue.push(root);
        used.states = 1;
        let mut cursor = 0;
        while let Some(&row) = queue.get(cursor) {
            for signal in Signal::ALL {
                if used.edges == limits.edges {
                    return Err(unknown("edges", used));
                }
                used.edges += 1;
                let rule = self.rule(row.node, signal).ok_or_else(invalid)?;
                let mask = rule.allowed(row.remaining);
                let proposed = controller
                    .choose(row.node, row.remaining, signal)
                    .ok_or_else(invalid)?;
                if mask & proposed.bit() == 0 {
                    let len = horizon - usize::from(row.remaining);
                    if len > limits.witness_ticks {
                        return Err(unknown("witness ticks", used));
                    }
                    let node = &self
                        .spec
                        .nodes
                        .get(usize::from(row.node))
                        .ok_or_else(invalid)?
                        .name;
                    let bytes = len * size_of::<Signal>() + node.len();
                    if bytes > limits.scratch_bytes - used.scratch_bytes {
                        return Err(unknown("scratch bytes", used));
                    }
                    used.witness_ticks = len;
                    used.scratch_bytes += bytes;
                    let mut signals = Vec::with_capacity(len);
                    signals.push(signal);
                    let mut parent = row.parent;
                    while let Some((i, x)) = parent {
                        signals.push(x);
                        parent = queue.get(i).ok_or_else(invalid)?.parent;
                    }
                    signals.reverse();
                    return Err(AdmissionError::Unsafe {
                        used,
                        witness: Violation {
                            node: node.clone(),
                            remaining: row.remaining,
                            signals,
                            proposed,
                            mask,
                        },
                    });
                }
                if mask & Action::Hold.bit() != 0 {
                    let next = Row {
                        node: rule.next.ok_or_else(invalid)?,
                        remaining: row.remaining.checked_sub(1).ok_or_else(invalid)?,
                        parent: Some((cursor, signal)),
                    };
                    let mark = seen.get_mut(next.index(nodes)).ok_or_else(invalid)?;
                    if *mark == 0 {
                        if queue.len() == capacity {
                            return Err(unknown(
                                if capacity == limits.states {
                                    "states"
                                } else {
                                    "scratch bytes"
                                },
                                used,
                            ));
                        }
                        *mark = 1;
                        queue.push(next);
                        used.states += 1;
                    }
                }
            }
            cursor += 1;
        }
        controller.used = used;
        Ok(controller)
    }
}
