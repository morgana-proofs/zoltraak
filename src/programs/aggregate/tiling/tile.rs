use super::{
    CELL, CURSOR,
    address::{self, INDEX_BITS, PER_WORD},
};
use crate::dsl::typed::{ComponentBuilder, Word, lower_with};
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
            Self::Bit => &[0],
            Self::Keccak => &[0, 1, 2],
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
    let inputs = descriptor + 8;
    let definition = lower_with(inputs, |b| {
        let [child, index, h, a] = b.input_words();
        let zero = Word::constant(0);
        let one = Word::constant(1);
        let view = usize::from(!matches!(kind, Kind::Word));
        let packed = b.input_word_vec(descriptor - 4);
        b.receive_words(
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
        let mut sums = b.input_words::<8>();
        b.receive_words(CURSOR, &[&[child, index][..], &sums].concat());

        let mut keys: Vec<_> = address::chunks(l)
            .enumerate()
            .map(|(i, (axis, chunk))| {
                let [addr] = b.slice_words(
                    [&packed[i / PER_WORD]],
                    (INDEX_BITS * (i % PER_WORD)) as u8,
                    INDEX_BITS as u8,
                );
                [Word::constant(axis as u64), Word::constant(chunk as u64), addr]
            })
            .collect();
        let shift = if matches!(kind, Kind::Word) { 6 } else { 0 };
        let [row] = b.add_words32([&h], [&Word::constant(shift)]);
        keys.extend([[Word::constant(4), Word::constant(shift), h], [Word::constant(5), row, a]]);
        if shift != 0 {
            keys.push([Word::constant(6), zero, zero]);
        }
        for &query in kind.queries() {
            let reads = b.advice_word_vec("words", &[], 3 * keys.len());
            let mut product = b.words2field(&[one, zero]);
            for (&[axis, chunk, addr], &[counter, lo, hi]) in keys.iter().zip(reads.as_chunks::<3>().0) {
                let [prev] = b.slice_words([&counter], 0, 32);
                let [next] = b.slice_words([&counter], 32, 32);
                b.assert_word_sums([&prev], [&one], [&next], 32);
                let cell = |time| {
                    [child, Word::constant(query as u64), axis, chunk, addr, time, lo, hi]
                };
                b.receive_words(CELL, &cell(prev));
                b.send_words(CELL, &cell(next));
                let value = b.words2field(&[lo, hi]);
                [product] = b.mul_fields([&product], [&value]);
            }
            let product = b.field2words(&product);
            for (sum, part) in sums[2 * query..2 * query + 2].iter_mut().zip(product) {
                [*sum] = b.xor_words([sum], [&part]);
            }
        }
        sums[6 + view] = one;
        let [next] = b.add_words32([&index], [&one]);
        b.send_words(CURSOR, &[&[child, next][..], &sums].concat());
        b.return_words(&sums);
    }).expect("valid recursive tile definition");
    Definition::word(None, inputs, 8, definition)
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
    let shift = if matches!(kind, Kind::Word) { 6 } else { 0 };
    for &q in kind.queries() {
        let chunks = address::chunks(l).enumerate().map(|(i, (axis, j))| {
            let addr =
                packed[i / PER_WORD] >> (INDEX_BITS * (i % PER_WORD)) & ((1 << INDEX_BITS) - 1);
            [q, axis, j, addr as usize]
        });
        let prefixes = [[q, 4, shift, h.into()], [q, 5, usize::from(h) + shift, a.into()]];
        let basis = (shift != 0).then_some([q, 6, 0, 0]);
        for key in chunks.chain(prefixes).chain(basis) {
            advice.extend(cells.read(key)?);
        }
    }
    Ok(advice)
}
