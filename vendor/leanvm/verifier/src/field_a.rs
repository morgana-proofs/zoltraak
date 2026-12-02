//! The common K embedding and quadratic-coordinate view of the GHASH field.
//! Both prover and verifier use Flock arithmetic; these are basis operations
//! within A, not conversions to the former challenge field.
use flock_field::F128 as A;
pub const K_GENERATOR: A = A::new(0x51d038012f17b033, 0x006c21cb00c0dc58);
pub const Y: A = A::new(2, 0);

pub fn embed(word: u64) -> A {
    if word <= 1 {
        return A::new(word, 0);
    }
    static TABLE: std::sync::OnceLock<[[A; 256]; 8]> = std::sync::OnceLock::new();
    let table = TABLE.get_or_init(|| {
        let mut power = A::ONE;
        std::array::from_fn(|_| {
            let basis: [A; 8] = std::array::from_fn(|_| {
                let p = power;
                power *= K_GENERATOR;
                p
            });
            let mut row = [A::ZERO; 256];
            for i in 1usize..256 {
                let b = i.trailing_zeros() as usize;
                row[i] = row[i ^ (1 << b)] + basis[b];
            }
            row
        })
    });
    word.to_le_bytes()
        .iter()
        .enumerate()
        .fold(A::ZERO, |v, (i, &b)| v + table[i][b as usize])
}
pub fn from_coeffs(a: u64, b: u64) -> A {
    if b == 0 {
        return embed(a);
    }
    embed(a) + Y * embed(b)
}
pub fn coeffs(value: A) -> [u64; 2] {
    if value.hi == 0 && value.lo <= 1 {
        return [value.lo, 0];
    }
    static TABLE: std::sync::OnceLock<[[u128; 256]; 16]> = std::sync::OnceLock::new();
    let table = TABLE.get_or_init(|| {
        let mut pivots = [(0u128, 0u128); 128];
        for i in 0..128 {
            let a = if i < 64 {
                embed(1 << i)
            } else {
                Y * embed(1 << (i - 64))
            };
            let mut v = u128::from(a.lo) | (u128::from(a.hi) << 64);
            let mut c = 1u128 << i;
            while v != 0 {
                let b = 127 - v.leading_zeros() as usize;
                if pivots[b].0 == 0 {
                    pivots[b] = (v, c);
                    break;
                }
                v ^= pivots[b].0;
                c ^= pivots[b].1;
            }
            assert_ne!(v, 0, "quadratic K basis must span A");
        }
        let basis: [u128; 128] = std::array::from_fn(|i| {
            let (mut v, mut c) = (1u128 << i, 0);
            while v != 0 {
                let b = 127 - v.leading_zeros() as usize;
                v ^= pivots[b].0;
                c ^= pivots[b].1;
            }
            c
        });
        std::array::from_fn(|byte| {
            let mut row = [0; 256];
            for i in 1usize..256 {
                let b = i.trailing_zeros() as usize;
                row[i] = row[i ^ (1 << b)] ^ basis[8 * byte + b];
            }
            row
        })
    });
    let value = value
        .lo
        .to_le_bytes()
        .into_iter()
        .chain(value.hi.to_le_bytes())
        .enumerate()
        .fold(0, |v, (i, b)| v ^ table[i][b as usize]);
    [value as u64, (value >> 64) as u64]
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn k_embedding_and_quadratic_coordinates() {
        for (a, b) in [
            (0, 0),
            (1, 2),
            (u64::MAX, 1 << 63),
            (0xdeadbeef, 0xfedcba9876543210),
        ] {
            assert_eq!(coeffs(from_coeffs(a, b)), [a, b]);
            assert_eq!(
                embed((super::super::field::K(a) * super::super::field::K(b)).0),
                embed(a) * embed(b)
            );
            let mut p = embed(a);
            for _ in 0..64 {
                p = p.square();
            }
            assert_eq!(p, embed(a));
        }
    }
}
