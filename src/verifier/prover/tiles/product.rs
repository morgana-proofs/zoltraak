//! On a tile the selector is a scalar times an equality polynomial. Binding
//! one coordinate updates just that scalar. Only the shared witness folds.
use super::*;
use crate::kernels::sumcheck::{fold_adjacent, product_round};
use primitives::multilinear::eq_table_serial;
use std::collections::HashMap;

// WHIR's cache-resident low equality table. A high weight scales the two
// coefficients of an entire row after the donor has computed its dots.
const ROW_BITS: usize = 10;

fn message(pieces: &[Piece], round: usize, witness: &[F128]) -> [F128; 3] {
    let mut indices = HashMap::new();
    let mut tables = Vec::new();
    let mut rows = Vec::new();
    let mut singletons = [F128::ZERO; 2];
    for pc in pieces {
        let start = pc.base >> round;
        if pc.scale == F128::ZERO || start / 2 >= witness.len() / 2 {
            continue;
        }
        let free = pc.point.get(round..).unwrap_or_default();
        if free.is_empty() {
            // The selector now fixes a single address. Its sibling still
            // participates in the quadratic coefficient of the product.
            let even = start & !1;
            if start == even {
                singletons[0] += pc.scale * witness[even];
            }
            singletons[1] += pc.scale * (witness[even] + witness[even + 1]);
            continue;
        }
        let (low, high) = free.split_at(free.len().min(ROW_BITS));
        let table = *indices.entry(low).or_insert_with(|| {
            tables.push(eq_table_serial(low));
            tables.len() - 1
        });
        let row_size = 1 << low.len();
        let live = (1 << free.len()).min(witness.len() - start);
        if high.is_empty() {
            rows.push((&witness[start..start + live], table, pc.scale));
            continue;
        }
        let count = live.div_ceil(row_size);
        let high = crate::kernels::packed::eq_prefix(high, count);
        for (values, h) in witness[start..start + live].chunks(row_size).zip(high) {
            rows.push((values, table, pc.scale * h));
        }
    }
    let coeffs = |i: usize| {
        let (values, table, scale) = rows[i];
        let msg = product_round(values, &tables[table][..values.len()]);
        [scale * msg[0], scale * msg[2]]
    };
    let add = |[a, b]: [F128; 2], [c, d]: [F128; 2]| [a + c, b + d];
    let [a, b] = if witness.len() < 4096 {
        (0..rows.len()).map(coeffs).fold(singletons, add)
    } else {
        add(
            singletons,
            parallel::map_reduce(rows.len(), || [F128::ZERO; 2], coeffs, add),
        )
    };
    [a, F128::ZERO, b]
}

pub(super) fn word_product(
    ps: &mut ProverState,
    width: usize,
    mut pieces: Vec<Piece>,
    mut witness: Vec<F128>,
) -> (Vec<F128>, F128) {
    let mut live = witness.len();
    witness.resize(live.next_multiple_of(2), F128::ZERO);
    let mut scratch = vec![F128::ZERO; live.div_ceil(2).next_multiple_of(2)];
    let mut point = Vec::with_capacity(width);
    for i in 0..width {
        if !live.is_multiple_of(2) {
            witness[live] = F128::ZERO;
        }
        let values = &witness[..live.next_multiple_of(2)];
        ps.add_round_poly(&message(&pieces, i, values), false);
        let r = ps.sample();
        point.push(r);
        for pc in &mut pieces {
            let q = pc.point.get(i).copied().unwrap_or_else(|| {
                if pc.base >> i & 1 == 0 {
                    F128::ZERO
                } else {
                    F128::ONE
                }
            });
            pc.scale *= F128::ONE + r + q;
        }
        live = live.div_ceil(2);
        let out = &mut scratch[..live];
        if live < 2048 {
            fold_adjacent(out, values, r);
        } else {
            parallel::chunks_mut(out, 2048, |i, dst| {
                fold_adjacent(dst, &values[4096 * i..][..2 * dst.len()], r);
            });
        }
        std::mem::swap(&mut witness, &mut scratch);
    }
    (point, witness.first().copied().unwrap_or(F128::ZERO))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tile_rounds_match_dense_rounds_with_overlap_and_unwritten_siblings() {
        let width = 13;
        let make = |base, bits, seed| Piece {
            base,
            point: (0..bits)
                .map(|i| F128::new(7 * i + seed, 19 + seed))
                .collect(),
            scale: F128::new(seed, seed + 3),
        };
        for live in [0, 1, 4099] {
            let mut f = (0..live)
                .map(|i| F128::new(13 * i as u64 + 91, i as u64 + 19))
                .collect::<Vec<_>>();
            let pieces = vec![
                make(0, 13, 11),
                make(2048, 11, 6),
                make(4096, 4, 17),
                make(4099, 0, 7),
                make(8191, 0, 83),
            ];
            let mut w = vec![F128::ZERO; 1 << width];
            for p in &pieces {
                for (v, e) in w[p.base..].iter_mut().zip(eq_table(&p.point)) {
                    *v += p.scale * e;
                }
            }
            let state = || ProverState::from_label(b"tiled word sumcheck");
            let (mut actual, mut reference) = (state(), state());
            let result = word_product(&mut actual, width, pieces, f.clone());
            f.resize(w.len(), F128::ZERO);
            let (r, _, v) = poly::product(&mut reference, w, f);
            assert_eq!(result, (r, v));
            assert_eq!(actual.into_proof().stream, reference.into_proof().stream);
        }
    }
}
