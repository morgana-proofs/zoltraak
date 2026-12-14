//! Boolean mixer shared by the benchmark and the RS64 regression tests.
use rcs::{
    Component,
    description::{
        AffineBit, Layer, Relation,
        WordSource::{Constant, Witness},
    },
};

/// The entry consumes the public call and constrains its only word to zero.
pub fn entry() -> Component {
    let constraints = Layer {
        left: vec![AffineBit::default(); 64],
        right: vec![AffineBit::default(); 64],
        add: (0..64).map(AffineBit::wire).collect(),
    };
    Component {
        witness_words: 1,
        relation: Relation::R1cs { constraints },
        left: vec![],
        right: vec![vec![Constant(0), Constant(0)]],
    }
}

/// Each instance holds its address, value and one product word per round.
/// The bare benchmark omits the public cell. Tests also exercise constant
/// terms in partial packs via an extra product and a zero check.
pub fn mixer(rounds: usize, bare: bool, extra_check: bool) -> Component {
    let mut constraints = Layer::default();
    let mut check = |a, b, c| {
        constraints.left.push(a);
        constraints.right.push(b);
        constraints.add.push(c);
    };
    let mut x: Vec<_> = (64..128).map(AffineBit::wire).collect();
    let mut next = 128;
    for _ in 0..rounds {
        x = (0..64)
            .map(|i| {
                let other = x[(i + 7) % 64].clone().xor(x[(i + 13) % 64].clone());
                let product = AffineBit::wire(next);
                next += 1;
                check(x[i].clone(), other, product.clone());
                product.xor(x[(i + 1) % 64].clone())
            })
            .collect();
    }
    if extra_check {
        let masked = AffineBit::wire(next);
        check(
            x[0].clone().xor(AffineBit::constant(true)),
            x[1].clone().xor(AffineBit::constant(true)),
            masked.clone(),
        );
        check(masked, x[0].clone(), AffineBit::default());
        for bit in 1..64 {
            check(
                AffineBit::default(),
                AffineBit::default(),
                AffineBit::wire(next + bit),
            );
        }
        next += 64;
    } else if rounds == 0 {
        check(
            AffineBit::default(),
            AffineBit::default(),
            AffineBit::default(),
        );
    }
    Component {
        witness_words: next / 64,
        relation: Relation::R1cs { constraints },
        left: vec![],
        right: if bare {
            vec![]
        } else {
            vec![vec![Constant(2), Witness(0), Witness(1)]]
        },
    }
}

/// Execute a round's 64 gates together, in little-endian bit order.
pub fn frame(rounds: usize, address: usize, value: u64, extra_check: bool) -> Vec<u64> {
    let mut words = Vec::with_capacity(2 + rounds + usize::from(extra_check));
    words.extend([address as u64, value]);
    let mut x = value;
    for _ in 0..rounds {
        let product = x & (x.rotate_right(7) ^ x.rotate_right(13));
        words.push(product);
        x = product ^ x.rotate_right(1);
    }
    if extra_check {
        words.push(u64::from(x & 3 == 0));
    }
    words
}
