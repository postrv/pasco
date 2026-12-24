use crate::Values;

// Replace the smallest distinct weight by 0, the next by 1, and so on.
// Every comparison (including equality) is preserved by this relabeling.
pub(crate) fn weak_orders() -> impl Iterator<Item = Values> {
    (0..256u16)
        .map(|n| std::array::from_fn(|i| (n >> (2 * (3 - i))) & 3))
        .filter(|ranks: &Values| {
            let max = ranks.iter().copied().fold(0, u16::max);
            (0..=max).all(|r| ranks.contains(&r))
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_order_and_tie_has_exactly_one_representative() {
        let orders: std::collections::BTreeSet<_> = weak_orders().collect();
        assert_eq!(orders.len(), 75);
        for n in 0..256u16 {
            let weights: Values = std::array::from_fn(|i| (n >> (2 * i)) & 3);
            let mut levels = weights.to_vec();
            levels.sort();
            levels.dedup();
            let ranks = weights.map(|w| levels.binary_search(&w).unwrap() as u16);
            assert!(orders.contains(&ranks));
        }
    }
}
