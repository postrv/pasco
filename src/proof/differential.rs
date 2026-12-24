use super::wire::encode_lemma;
use super::{CertifiedLemma, Merge, Rewrite::*, Selection, VerifyFuel};
use crate::Fuel;
use crate::orders::weak_orders;
use crate::tags::{self, Flock, MinSheepCanonical, MinSheepIndependent, MinWeight, Sheep, Tag};

fn flock(weights: [u16; 4]) -> Flock {
    Flock::try_from(std::array::from_fn(|i| Sheep {
        tag: Tag(i as u16),
        kg: weights[i],
    }))
    .unwrap()
}

// The 24 strict orders give every possible leaf priority, including merges
// where the right operand's wire receives the left operand's winning record.
fn priorities() -> impl Iterator<Item = [usize; 4]> {
    weak_orders()
        .filter(|ranks| ranks.contains(&3))
        .map(|ranks| ranks.map(usize::from))
}

#[test]
fn tag_rewrites_match_the_four_wire_selector_for_every_priority_and_tie() {
    let reference = tags::verify::<MinSheepCanonical>(&"01 02 03".parse().unwrap()).unwrap();
    for order @ [a, b, c, d] in priorities() {
        let ab = a.min(b);
        let cd = c.min(d);
        let root = Merge(ab, cd);
        let scan = [Merge(a, b), Merge(ab, c), Merge(ab.min(c), d)];
        let padded = [scan[0], Merge(ab, ab), scan[1], scan[2]];
        let tree = [Merge(a, b), Merge(c, d), root];
        let fuel = &mut VerifyFuel::new(200);
        let initial = Selection::<MinSheepIndependent, 4>::verify(&padded, fuel).unwrap();
        let linear = initial
            .check_upgrade(&scan, &[Idempotent(1)], fuel)
            .unwrap();
        let balanced = linear.check_upgrade(&tree, &[AssocRight(1)], fuel).unwrap();
        // Apply a certified local proof across a deleted slot.
        let bytes = encode_lemma::<MinSheepIndependent, 4>(&scan, &tree, &[AssocRight(1)]).unwrap();
        let lemma = CertifiedLemma::<MinSheepIndependent>::verify::<4>(&bytes, fuel).unwrap();
        let edits = [
            Idempotent(1),
            ApplyLemma {
                id: 0,
                slot: 0,
                offset: 0,
            },
        ];
        let cached = initial.check_with(&tree, &edits, &[lemma], fuel).unwrap();
        let restored = balanced
            .check_upgrade(&scan, &[AssocLeft(1)], fuel)
            .unwrap();
        let parallel = balanced
            .check_upgrade(&[tree[1], tree[0], root], &[CommuteDisjoint(0)], fuel)
            .unwrap();

        for weights in weak_orders() {
            // Give the canonical selector the same tie priority, then translate
            // its winning position back to the original tag.
            let reordered = flock(order.map(|i| weights[i]));
            let Tag(rank) = reference.run(&reordered, &mut Fuel::new(3)).unwrap();
            let expected = Tag(order[usize::from(rank)] as u16);
            let batch = flock(weights);
            for program in [&initial, &linear, &balanced, &cached, &restored, &parallel] {
                assert_eq!(
                    program.run(&batch, &mut Fuel::new(program.execution_fuel())),
                    Ok(expected),
                    "priority {order:?}, weights {weights:?}, program {program:?}"
                );
            }
        }
    }
}

#[test]
fn commuting_either_leaf_pairs_or_whole_subtrees_preserves_minimum_weight() {
    let reference = tags::verify::<MinWeight>(&"01 23 02".parse().unwrap()).unwrap();
    for [a, b, c, d] in priorities() {
        let tree = [Merge(a, b), Merge(c, d), Merge(a.min(b), c.min(d))];
        let fuel = &mut VerifyFuel::new(100);
        let original = Selection::<MinWeight, 4>::verify(&tree, fuel).unwrap();
        for (slot, &Merge(i, j)) in tree.iter().enumerate() {
            let mut swapped = tree;
            swapped[slot] = Merge(j, i);
            let next = original
                .check_upgrade(&swapped, &[Commute(slot)], fuel)
                .unwrap();
            for weights in weak_orders() {
                let batch = flock(weights);
                let expected = reference.run(&batch, &mut Fuel::new(3)).unwrap();
                for program in [&original, &next] {
                    assert_eq!(
                        program.run(&batch, &mut Fuel::new(program.execution_fuel())),
                        Ok(expected)
                    );
                }
            }
        }
    }
}
