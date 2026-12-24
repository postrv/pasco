//! Best-effort clearing of the owned input buffers and temporary wires.
//! Safe Rust has no guarantee of physical erasure or constant machine timing.

use crate::proof::{RunError, reserved};
use crate::tags::{Sheep, Tag};
use std::ops::{Deref, DerefMut};

pub(crate) trait Wire: Copy {
    const ZERO: Self;
}

impl Wire for u16 {
    const ZERO: Self = 0;
}

impl Wire for Sheep {
    const ZERO: Self = Sheep { tag: Tag(0), kg: 0 };
}

pub(crate) fn clear<T: Wire>(wires: &mut [T]) {
    wires.fill(T::ZERO);
    std::hint::black_box(wires);
}

/// Allocated only after charging for every input wire. Drop runs on
/// success, early exit and out-of-fuel returns alike.
pub(crate) struct Scratch<T: Wire>(Vec<T>);

impl<T: Wire> Scratch<T> {
    pub(crate) fn copy_from(input: &[T]) -> Result<Self, RunError> {
        let mut wires = reserved(input.len()).map_err(|_| RunError::AllocationFailed)?;
        wires.extend_from_slice(input);
        Ok(Self(wires))
    }
}

impl<T: Wire> Deref for Scratch<T> {
    type Target = [T];

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<T: Wire> DerefMut for Scratch<T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<T: Wire> Drop for Scratch<T> {
    fn drop(&mut self) {
        clear(&mut self.0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clearing_the_copy_clears_tags_and_weights_but_preserves_the_source() {
        let input = [Sheep {
            tag: Tag(2),
            kg: 42,
        }];
        let mut scratch = Scratch::copy_from(&input).unwrap();
        clear(&mut scratch);
        assert_eq!(&*scratch, &[Sheep::ZERO]);
        assert_eq!(input[0].kg, 42);
    }
}
