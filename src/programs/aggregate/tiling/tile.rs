use super::{
    CELL, CURSOR,
    address::{self, INDEX_BITS, PER_WORD},
};
use crate::dsl::{Builder, Word};
use crate::programs::aggregate::{field::Definition, fold::Layout, shape::ADMISSIBLE};

#[derive(Clone, Copy)]
pub(super) enum Kind {
    Word,
    Bit,
    Keccak,
}
impl Kind {
    fn queries(self) -> &'static [usize] {
        match self {
            Self::Word => &[0],
            Self::Bit => &[1],
            Self::Keccak => &[1, 2, 3],
        }
    }
    #[cfg(feature = "prover")]
    pub(super) fn id(self) -> usize {
        match self {
            Self::Word => super::WORD_TILE,
            Self::Bit => super::BIT_TILE,
            Self::Keccak => super::KECCAK_TILE,
        }
    }
}

// The first four words identify the descriptor and its two matched-prefix
// positions. The fixed-suffix addresses follow, packed into machine words.
pub(super) fn definition(l: Layout, kind: Kind) -> Definition {
    let nchunks = address::chunks(l).count();
    let descriptor = 4 + nchunks.div_ceil(PER_WORD);
    let inputs = descriptor + 10;
    let mut b = Builder::new(inputs);
    let [child, index, h, a] = std::array::from_fn(|i| b.input(i));
    let zero = Word::constant(0);
    let one = Word::constant(1);
    let view = usize::from(!matches!(kind, Kind::Word));
    let packed: Vec<_> = (4..descriptor).map(|i| b.input(i)).collect();
    b.receive(
        ADMISSIBLE,
        &[
            &[
                child,
                index,
                Word::constant(view as u64),
                Word::constant(matches!(kind, Kind::Keccak) as u64),
                h,
                a,
            ][..],
            &packed,
        ]
        .concat(),
    );
    let mut sums: [Word; 10] = std::array::from_fn(|i| b.input(descriptor + i));
    b.receive(CURSOR, &[&[child, index][..], &sums].concat());

    let mut keys: Vec<_> = address::chunks(l)
        .enumerate()
        .map(|(i, (axis, chunk))| {
            let addr = b.slice(
                packed[i / PER_WORD],
                (INDEX_BITS * (i % PER_WORD)) as u8,
                INDEX_BITS as u8,
            );
            [
                Word::constant(axis as u64),
                Word::constant(chunk as u64),
                addr,
            ]
        })
        .collect();
    keys.extend([[Word::constant(4), zero, h], [Word::constant(5), h, a]]);
    for &query in kind.queries() {
        let reads = b.advice("words", &[], 3 * keys.len());
        let mut product = [one, zero];
        for (&[axis, chunk, addr], &[counter, lo, hi]) in keys.iter().zip(reads.as_chunks::<3>().0)
        {
            let prev = b.slice(counter, 0, 32);
            let next = b.slice(counter, 32, 32);
            b.assert_add32(prev, one, next);
            let cell = |t| {
                [
                    child,
                    Word::constant(query as u64),
                    axis,
                    chunk,
                    addr,
                    t,
                    lo,
                    hi,
                ]
            };
            b.receive(CELL, &cell(prev));
            b.send(CELL, &cell(next));
            product = b.mul128(product, [lo, hi]);
        }
        for (sum, part) in sums[2 * query..2 * query + 2].iter_mut().zip(product) {
            *sum = b.xor(*sum, part);
        }
    }
    sums[8 + view] = one;
    let next = b.add32(index, one);
    b.send(CURSOR, &[&[child, next][..], &sums].concat());
    Definition::word(None, inputs, sums.len(), b.finish_permutation(&sums))
}

#[cfg(feature = "prover")]
pub(super) fn witness(
    l: Layout,
    kind: Kind,
    packed: &[u64],
    h: u8,
    a: u8,
    cells: &mut super::lookup::Tables<'_>,
) -> crate::Result<Vec<u64>> {
    let mut advice =
        Vec::with_capacity(3 * kind.queries().len() * (address::chunks(l).count() + 2));
    for &q in kind.queries() {
        let chunks = address::chunks(l).enumerate().map(|(i, (axis, j))| {
            let addr =
                packed[i / PER_WORD] >> (INDEX_BITS * (i % PER_WORD)) & ((1 << INDEX_BITS) - 1);
            [q, axis, j, addr as usize]
        });
        for key in chunks.chain([[q, 4, 0, h.into()], [q, 5, h.into(), a.into()]]) {
            advice.extend(cells.read(key)?);
        }
    }
    Ok(advice)
}
