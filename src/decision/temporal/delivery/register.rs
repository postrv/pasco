//! The rollout register is the effect. Its state and the complete receipt
//! share one mirrored transaction. Only the two canonical images in
//! proofs/Register.lean are valid for a particular terminal intent.

use super::{Action, DeliveryError, Disposition, PendingDelivery, Rollout};
use crate::decision::temporal::journal::{CAPACITY, Journal};
use crate::digest::{Digest, Hasher};
use std::{io::Write, path::Path};

type Payload = [u8; CAPACITY];

pub(super) struct Register {
    journal: Journal,
    initial: u16,
}

fn receiver_scope(scope: Digest, initial: u16) -> Result<Digest, DeliveryError> {
    if !(1..10_000).contains(&initial) {
        return Err(DeliveryError::Conflict);
    }
    let mut h = Hasher::new();
    h.update(b"Pasco rollout register v1\0");
    h.update(scope.as_bytes());
    h.update(&initial.to_le_bytes());
    Ok(h.finalize())
}

fn image(initial: u16, applied: Option<PendingDelivery>) -> Result<Rollout, DeliveryError> {
    let (candidate_bps, frozen) = match applied.map(|i| i.action) {
        None => (initial, false),
        Some(Action::Advance) => (10_000, false),
        Some(Action::Rollback) => (0, false),
        Some(Action::Pause) => (initial, true),
        Some(Action::Hold) => return Err(DeliveryError::Conflict),
    };
    Ok(Rollout {
        candidate_bps,
        frozen,
        applied,
    })
}

fn encode(state: Rollout) -> Result<Payload, DeliveryError> {
    let mut bytes = [0; CAPACITY];
    let mut dst = &mut bytes[..];
    let mut put = |field: &[u8]| dst.write_all(field).map_err(|_| DeliveryError::Conflict);
    put(b"PRR1")?;
    put(&state.candidate_bps.to_le_bytes())?;
    put(&[u8::from(state.frozen), u8::from(state.applied.is_some())])?;
    if let Some(intent) = state.applied {
        for word in [
            intent.deployment,
            intent.stage,
            intent.sink_id,
            intent.epoch,
            intent.tick,
        ] {
            put(&word.to_le_bytes())?;
        }
        put(&[intent.action as u8])?;
        put(intent.key.as_bytes())?;
    }
    Ok(bytes)
}

// The sender supplies the expected intent from its durable checkpoint.
// Compare every byte, including padding. Never trust a key alone, nor let
// a valid checksum turn a spent register into an unused one.
fn restore(
    initial: u16,
    expected: Option<PendingDelivery>,
    generation: u64,
    bytes: &Payload,
) -> Result<Rollout, DeliveryError> {
    let applied = match (generation, expected) {
        (0, _) => None,
        (1, Some(i)) => Some(i),
        _ => return Err(DeliveryError::Conflict),
    };
    let state = image(initial, applied)?;
    if *bytes != encode(state)? {
        return Err(DeliveryError::Conflict);
    }
    Ok(state)
}

impl Register {
    pub(super) fn create(path: &Path, scope: Digest, initial: u16) -> Result<Self, DeliveryError> {
        let scope = receiver_scope(scope, initial)?;
        let journal = Journal::create(path, scope, &encode(image(initial, None)?)?)?;
        Ok(Self { journal, initial })
    }

    pub(super) fn open(path: &Path, scope: Digest, initial: u16) -> Result<Self, DeliveryError> {
        let journal = Journal::open(path, receiver_scope(scope, initial)?)?;
        Ok(Self { journal, initial })
    }

    pub(super) fn inspect(
        &mut self,
        expected: Option<PendingDelivery>,
    ) -> Result<Rollout, DeliveryError> {
        self.journal.transact_versioned(|generation, bytes| {
            let state = restore(self.initial, expected, generation, bytes)?;
            Ok((None, state))
        })
    }

    pub(super) fn apply(
        &mut self,
        intent: PendingDelivery,
    ) -> Result<(Rollout, Disposition), DeliveryError> {
        let next = image(self.initial, Some(intent))?;
        self.journal.transact_versioned(|generation, bytes| {
            let state = restore(self.initial, Some(intent), generation, bytes)?;
            if state.applied.is_some() {
                return Ok((None, (state, Disposition::Replayed)));
            }
            Ok((Some(encode(next)?), (next, Disposition::Applied)))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::digest::sha256;
    use std::fs;

    const INITIAL: u16 = 500;
    const INTENT: PendingDelivery = PendingDelivery {
        deployment: 7,
        stage: 2,
        sink_id: 11,
        epoch: 3,
        tick: 660,
        action: Action::Rollback,
        key: Digest::ZERO,
    };

    #[test]
    fn all_bytes_and_the_generation_must_match_the_effect() {
        for (generation, applied) in [(0, None), (1, Some(INTENT))] {
            let state = image(INITIAL, applied).unwrap();
            let payload = encode(state).unwrap();
            assert_eq!(&payload[..4], b"PRR1");
            assert_eq!(
                restore(INITIAL, Some(INTENT), generation, &payload).unwrap(),
                state
            );
            for other in [1 - generation, 2, u64::MAX] {
                assert!(matches!(
                    restore(INITIAL, Some(INTENT), other, &payload),
                    Err(DeliveryError::Conflict)
                ));
            }
            for offset in 0..CAPACITY {
                let mut changed = payload;
                changed[offset] ^= 1;
                assert!(matches!(
                    restore(INITIAL, Some(INTENT), generation, &changed),
                    Err(DeliveryError::Conflict)
                ));
            }
        }
    }

    #[test]
    fn scope_and_initial_share_are_bound_before_creation() {
        let scope = sha256(b"effect");
        let register = receiver_scope(scope, INITIAL).unwrap();
        assert_ne!(register, scope);
        assert_ne!(register, receiver_scope(scope, 1).unwrap());
        assert_ne!(register, receiver_scope(Digest::ZERO, INITIAL).unwrap());
        assert!(receiver_scope(scope, 9_999).is_ok());
        for bps in [0, 10_000, u16::MAX] {
            assert!(matches!(
                receiver_scope(scope, bps),
                Err(DeliveryError::Conflict)
            ));
        }
    }

    #[test]
    fn replay_by_a_stale_peer_or_after_restart_does_not_recommit() {
        let scope = sha256(b"effect");
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("pasco-prr1-{}-{nonce}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        for (action, candidate_bps, frozen) in [
            (Action::Advance, 10_000, false),
            (Action::Rollback, 0, false),
            (Action::Pause, INITIAL, true),
        ] {
            let path = dir.join(action.name());
            let mut register = Register::create(&path, scope, INITIAL).unwrap();
            let mut stale = Register::open(&path, scope, INITIAL).unwrap();
            assert!(Register::open(&path, scope, INITIAL + 1).is_err());
            assert!(Journal::open(&path, scope).is_err());
            let intent = PendingDelivery { action, ..INTENT };
            assert!(matches!(
                register.apply(PendingDelivery {
                    action: Action::Hold,
                    ..intent
                }),
                Err(DeliveryError::Conflict)
            ));
            assert_eq!(
                register.inspect(None).unwrap(),
                image(INITIAL, None).unwrap()
            );
            let expected = Rollout {
                candidate_bps,
                frozen,
                applied: Some(intent),
            };
            assert_eq!(
                register.apply(intent).unwrap(),
                (expected, Disposition::Applied)
            );
            let committed = fs::read(&path).unwrap();
            drop(register);
            let mut reopened = Register::open(&path, scope, INITIAL).unwrap();
            for peer in [&mut stale, &mut reopened] {
                assert_eq!(peer.inspect(Some(intent)).unwrap(), expected);
                assert_eq!(
                    peer.apply(intent).unwrap(),
                    (expected, Disposition::Replayed)
                );
                assert!(matches!(peer.inspect(None), Err(DeliveryError::Conflict)));
                for conflict in [
                    PendingDelivery {
                        deployment: 8,
                        ..intent
                    },
                    PendingDelivery { stage: 9, ..intent },
                    PendingDelivery {
                        sink_id: 10,
                        ..intent
                    },
                    PendingDelivery { epoch: 4, ..intent },
                    PendingDelivery {
                        tick: 720,
                        ..intent
                    },
                    PendingDelivery {
                        action: if action == Action::Advance {
                            Action::Rollback
                        } else {
                            Action::Advance
                        },
                        ..intent
                    },
                    PendingDelivery {
                        key: sha256(b"different"),
                        ..intent
                    },
                ] {
                    assert!(matches!(peer.apply(conflict), Err(DeliveryError::Conflict)));
                }
                assert_eq!(fs::read(&path).unwrap(), committed);
            }
        }
        fs::remove_dir_all(dir).unwrap();
    }
}
