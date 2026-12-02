//! LeanVM experimental WHIR's adjacent-pair product and fold kernels.

use primitives::field::F128;

/// The donor's adjacent-pair product round, constant and quadratic coefficients.
pub(crate) fn product_round(a: &[F128], b: &[F128]) -> [F128; 3] {
    let (zero, infinity) = pcs::whir::__adjacent_dots(a, b);
    [zero, F128::ZERO, infinity]
}

pub(crate) fn fold_adjacent(out: &mut [F128], values: &[F128], r: F128) {
    #[cfg(feature = "flock")]
    primitives::field::gf2_64x2::fold_adjacent(out, values, r);
    #[cfg(not(feature = "flock"))]
    pcs::whir::__fold_adjacent(out, values, r);
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn donor_adjacent_kernels_match_direct_pairs_and_odd_zero_padding() {
        for n in [
            0usize, 1, 2, 7, 8, 15, 16, 17, 63, 64, 65, 127, 128, 255, 256,
        ] {
            let a = (0..n)
                .map(|i| F128::new((i + 3) as u64, (7 * i + 1) as u64))
                .collect::<Vec<_>>();
            let b = (0..n)
                .map(|i| F128::new((11 * i + 9) as u64, (13 * i + 2) as u64))
                .collect::<Vec<_>>();
            let zero = a
                .as_chunks::<2>()
                .0
                .iter()
                .zip(b.as_chunks::<2>().0)
                .map(|(a, b)| a[0] * b[0])
                .sum();
            let infinity = a
                .as_chunks::<2>()
                .0
                .iter()
                .zip(b.as_chunks::<2>().0)
                .map(|(a, b)| (a[0] + a[1]) * (b[0] + b[1]))
                .sum();
            assert_eq!(product_round(&a, &b), [zero, F128::ZERO, infinity]);
            let mut padded = a;
            padded.resize(n.next_multiple_of(2), F128::ZERO);
            let r = F128::new(31, 17);
            let mut out = vec![F128::ZERO; n.div_ceil(2)];
            fold_adjacent(&mut out, &padded, r);
            let expected = padded
                .as_chunks::<2>()
                .0
                .iter()
                .map(|p| primitives::multilinear::interp(p[0], p[1], r))
                .collect::<Vec<_>>();
            assert_eq!(out, expected);
        }
    }
}
