//! EVM-specific. A 21 × 21 integer product fits the memory cost calculation.
//! Other widths may merit different circuits.
use crate::clean_dsl::{Aff, Builder, Src, buffer_op, scoped};

buffer_op! {
    fn mul21_native(x: 21, y: 21) -> 42 {
        let read = |[a, b, c]: [u8; 3]| u32::from_le_bytes([a, b, c, 0]) as u64;
        let product = (read(x) * read(y)).to_le_bytes();
        *product.first_chunk::<6>().unwrap()
    }
}

// Expand indices here so LLVM can discard all three loops when a caller
// reads only the product. The 19 shared indices are the private accumulators.
macro_rules! partial_products {
    ($($index:literal),*) => {
        // Row i holds all 21 products x[j] & y[i], without rounding rows to words.
        buffer_op! {
            fn mul21_factors(x: 21, y: 21) -> [441; 2] {
                let read = |[a, b, c]: [u8; 3]| u32::from_le_bytes([a, b, c, 0]);
                let (x, y) = (read(x), read(y));
                let mut rows = [[0; 56]; 2];
                let mut factor = |i: usize| {
                    let start = 21 * i;
                    let mask = 0x1f_ffff * ((y >> i) & 1);
                    for (row, word) in rows.iter_mut().zip([x, mask]) {
                        let bytes = (word << (start % 8)).to_le_bytes();
                        for j in 0..4 { row[start / 8 + j] |= bytes[j]; }
                    }
                };
                $(factor($index);)*
                factor(19);
                factor(20);
                rows
            }
        }

        // A_i is the remaining accumulator after emitting i low product bits.
        // A_1 follows from row 0, and A_21 is the high half of the claimed product.
        buffer_op! {
            fn mul21_accumulators(x: 21, y: 21) -> 399 {
                let read = |[a, b, c]: [u8; 3]| u32::from_le_bytes([a, b, c, 0]) as u64;
                let (x, y) = (read(x), read(y));
                let mut states = [0; 51];
                let mut accumulator = |row: usize| {
                    let i = row + 2;
                    let a = (x * (y & ((1 << i) - 1))) >> i;
                    let start = 21 * row;
                    let bytes = ((a as u32) << (start % 8)).to_le_bytes();
                    for j in 0..4 { states[start / 8 + j] |= bytes[j]; }
                };
                $(accumulator($index);)*
                *states.first_chunk::<50>().unwrap()
            }
        }

        // Check A_i + row_i = product[i] + 2 A_{i+1}. XOR recovers each carry-in.
        // Shift the majority equation one place to pin carry-in 0 and keep carry-out.
        // One low bit and 20 full 22-bit equations occupy exactly 441 bits.
        buffer_op! {
            fn mul21_checks(rows: 441, states: 399, product: 42) -> [441; 3] {
                let mut padded = [0; 51];
                padded[..50].copy_from_slice(&states);
                let read = |data: &[u8], i: usize| {
                    let start = 21 * i;
                    let word = *data[start / 8..].first_chunk::<4>().unwrap();
                    (u32::from_le_bytes(word) >> (start % 8)) & 0x1f_ffff
                };
                let mut out = [[0; 56]; 3];
                out[2][0] = (product[0] ^ rows[0]) & 1;
                let mut a = read(&rows, 0) >> 1;
                let mut p = [0; 8];
                p[..6].copy_from_slice(&product);
                let p = u64::from_le_bytes(p);
                let mut check = |j: usize| {
                    let i = j + 1;
                    let next = if i == 20 { (p >> 21) as u32 } else { read(&padded, j) };
                    let row = read(&rows, i);
                    let c = a ^ row ^ (next << 1) ^ ((p >> i) as u32 & 1);
                    let terms = [(a ^ c) << 1, (row ^ c) << 1, c ^ (c << 1)];
                    let start = 1 + j * 22;
                    for (dst, term) in out.iter_mut().zip(terms) {
                        let bytes = ((term & 0x3f_ffff) << (start % 8)).to_le_bytes();
                        for j in 0..4 { dst[start / 8 + j] |= bytes[j]; }
                    }
                    a = next;
                };
                $(check($index);)*
                check(19);
                out
            }
        }
    };
}

partial_products!(
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18
);

pub fn assert_mul21(
    b: &mut Builder,
    x: impl Into<Aff<21>>,
    y: impl Into<Aff<21>>,
    product: impl Into<Aff<42>>,
) {
    let (x, y) = (x.into(), y.into());
    let [xs, ys] = b.affine((x, y), mul21_factors());
    let rows = b.and(xs, ys);
    let states = b.static_advice((x, y), mul21_accumulators());
    let states = b.to_wtns(states);
    let [a, right, c] = b.affine((rows, states, product.into()), mul21_checks());
    b.assert_and(a, right, c);
}

scoped! {
    /// Full unsigned product. The output depends directly on a native multiply.
    pub fn mul21(b: &mut Builder, x: impl Into<Aff<21>>, y: impl Into<Aff<21>>) -> Src<42> {
        let (x, y) = (x.into(), y.into());
        let value = b.static_advice((x, y), mul21_native());
        let product = b.to_wtns(value);
        assert_mul21(b, x, y, product);
        product
    }
}
