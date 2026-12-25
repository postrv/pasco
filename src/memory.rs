//! Bounded wire scratch storage: stack fast-path for small widths, reusable
//! host-owned arenas for zero-allocation execution at any supported width,
//! and best-effort clearing on drop.
//! Safe Rust has no guarantee of physical erasure or constant machine timing.

use std::ops::{Deref, DerefMut};

use crate::proof::{MAX_WIDTH, ProofError, RunError, reserved};
use crate::tags::{Sheep, Tag};

/// Widths up to this threshold execute inline on the stack without touching
/// the global allocator.
pub const INLINE_WIRES: usize = 64;

pub(crate) trait Wire: Copy {
    const ZERO: Self;
}

impl Wire for u8 {
    const ZERO: Self = 0;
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

enum Storage<T: Wire> {
    Inline { buf: [T; INLINE_WIRES], len: usize },
    Heap(Vec<T>),
}

/// Allocated only after charging for every input wire. Small widths stay
/// inline on the stack. Drop clears active wire slots on every exit path.
pub(crate) struct Scratch<T: Wire>(Storage<T>);

impl<T: Wire> Scratch<T> {
    pub(crate) fn copy_from(input: &[T]) -> Result<Self, RunError> {
        if input.len() <= INLINE_WIRES {
            let mut buf = [T::ZERO; INLINE_WIRES];
            if let Some(dst) = buf.get_mut(..input.len()) {
                dst.copy_from_slice(input);
            }
            return Ok(Self(Storage::Inline {
                buf,
                len: input.len(),
            }));
        }
        let mut wires = reserved(input.len()).map_err(|_| RunError::AllocationFailed)?;
        wires.extend_from_slice(input);
        Ok(Self(Storage::Heap(wires)))
    }
}

impl<T: Wire> Deref for Scratch<T> {
    type Target = [T];

    fn deref(&self) -> &Self::Target {
        match &self.0 {
            Storage::Inline { buf, len } => buf.get(..*len).unwrap_or(&[]),
            Storage::Heap(wires) => wires,
        }
    }
}

impl<T: Wire> DerefMut for Scratch<T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        match &mut self.0 {
            Storage::Inline { buf, len } => buf.get_mut(..*len).unwrap_or(&mut []),
            Storage::Heap(wires) => wires,
        }
    }
}

impl<T: Wire> Drop for Scratch<T> {
    fn drop(&mut self) {
        clear(self);
    }
}

/// Pre-allocated, reusable host scratch memory for zero-allocation execution
/// up to `capacity` wires (capped at `MAX_WIDTH`). Every borrowed slice is
/// cleared when its guard drops, and the backing buffers clear on arena drop.
pub struct Arena {
    capacity: usize,
    u16s: Vec<u16>,
    sheep: Vec<Sheep>,
    bytes: Vec<u8>,
}

impl Arena {
    pub fn try_new(capacity: usize) -> Result<Self, ProofError> {
        if !(1..=MAX_WIDTH).contains(&capacity) {
            return Err(ProofError::InvalidWidth);
        }
        let mut u16s = reserved(capacity)?;
        u16s.resize(capacity, 0);
        let mut sheep = reserved(capacity)?;
        sheep.resize(capacity, Sheep::ZERO);
        let mut bytes = reserved(capacity)?;
        bytes.resize(capacity, 0);
        Ok(Self {
            capacity,
            u16s,
            sheep,
            bytes,
        })
    }

    pub fn capacity(&self) -> usize {
        self.capacity
    }

    pub(crate) fn borrow_u16<'a>(
        &'a mut self,
        input: &[u16],
    ) -> Result<ArenaSlice<'a, u16>, RunError> {
        borrow_from(&mut self.u16s, input)
    }

    pub(crate) fn borrow_sheep<'a>(
        &'a mut self,
        input: &[Sheep],
    ) -> Result<ArenaSlice<'a, Sheep>, RunError> {
        borrow_from(&mut self.sheep, input)
    }

    pub(crate) fn borrow_bytes<'a>(
        &'a mut self,
        len: usize,
    ) -> Result<ArenaSlice<'a, u8>, RunError> {
        let slice = self
            .bytes
            .get_mut(..len)
            .ok_or(RunError::AllocationFailed)?;
        Ok(ArenaSlice(slice))
    }
}

impl Drop for Arena {
    fn drop(&mut self) {
        clear(&mut self.u16s);
        clear(&mut self.sheep);
        clear(&mut self.bytes);
    }
}

fn borrow_from<'a, T: Wire>(
    backing: &'a mut [T],
    input: &[T],
) -> Result<ArenaSlice<'a, T>, RunError> {
    let slice = backing
        .get_mut(..input.len())
        .ok_or(RunError::AllocationFailed)?;
    slice.copy_from_slice(input);
    Ok(ArenaSlice(slice))
}

pub(crate) struct ArenaSlice<'a, T: Wire>(&'a mut [T]);

impl<T: Wire> Deref for ArenaSlice<'_, T> {
    type Target = [T];

    fn deref(&self) -> &Self::Target {
        self.0
    }
}

impl<T: Wire> DerefMut for ArenaSlice<'_, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.0
    }
}

impl<T: Wire> Drop for ArenaSlice<'_, T> {
    fn drop(&mut self) {
        clear(self.0);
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
        assert!(matches!(scratch.0, Storage::Inline { .. }));
        clear(&mut scratch);
        assert_eq!(&*scratch, &[Sheep::ZERO]);
        assert_eq!(input[0].kg, 42);
    }

    #[test]
    fn wide_scratch_falls_back_to_heap_and_arena_reuses_fixed_capacity() {
        let wide = [7u16; INLINE_WIRES + 8];
        let scratch = Scratch::copy_from(&wide).unwrap();
        assert!(matches!(scratch.0, Storage::Heap(_)));
        assert_eq!(scratch.len(), INLINE_WIRES + 8);

        let mut arena = Arena::try_new(INLINE_WIRES + 8).unwrap();
        let ptr_before = arena.u16s.as_ptr();
        {
            let mut slice = arena.borrow_u16(&wide).unwrap();
            assert_eq!(slice[0], 7);
            slice[0] = 99;
        }
        assert_eq!(arena.u16s.as_ptr(), ptr_before);
        assert!(arena.u16s.iter().all(|&v| v == 0));

        let mut small = Arena::try_new(4).unwrap();
        assert_eq!(
            small.borrow_u16(&wide).err(),
            Some(RunError::AllocationFailed)
        );
    }

    #[test]
    fn arena_borrow_bytes_clears_on_drop_and_enforces_capacity() {
        let mut arena = Arena::try_new(64).unwrap();
        assert_eq!(
            arena.borrow_bytes(65).err(),
            Some(RunError::AllocationFailed)
        );
        let ptr_before = arena.bytes.as_ptr();
        {
            let mut slice = arena.borrow_bytes(37).unwrap();
            assert_eq!(slice.len(), 37);
            for (i, b) in slice.iter_mut().enumerate() {
                *b = (i as u8).wrapping_add(1);
            }
        }
        assert_eq!(arena.bytes.as_ptr(), ptr_before);
        assert!(arena.bytes.iter().all(|&b| b == 0));
    }
}
