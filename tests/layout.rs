use rcs::description::{AffineBit, Layer, WordSource};
use rcs::{Component, Digest, Error, Program, Statement, Verifier};

const DOMAIN: Digest = Digest([9; 32]);

fn program() -> Program {
    let component = |witness_words, depth| Component {
        relation: Default::default(),
        witness_words,
        initial: vec![AffineBit::wire(0)],
        layers: (0..depth)
            .map(|_| Layer {
                left: vec![AffineBit::default()],
                right: vec![AffineBit::default()],
                add: vec![AffineBit::wire(0)],
            })
            .collect(),
        residual: vec![AffineBit::wire(0)],
        left: vec![],
        right: vec![],
    };
    let tuple = vec![WordSource::Constant(0)];
    let mut entry = component(1, 1);
    entry.right = vec![tuple.clone()];
    let mut repeated = component(3, 3);
    repeated.left = vec![tuple.clone()];
    repeated.right = vec![tuple.clone(); 2];
    let mut optional = component(17, 5);
    optional.left = vec![vec![WordSource::Constant(0); 5]];
    optional.right = vec![tuple];
    Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components: vec![entry, repeated, optional],
    }
}

fn statement(count: u32, optional: u32) -> Statement {
    Statement {
        counts: vec![1, count, optional],
        public_input: vec![],
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![vec![0]; count as usize],
        log_inv_rate: 1,
    }
}

#[test]
fn fixed_verifier_rejects_malformed_programs_at_construction() {
    let original = program();
    assert!(Verifier::new(&original, DOMAIN).is_ok());
    let mut cases = vec![];
    let mut bad = original.clone();
    bad.version -= 1;
    cases.push(bad);
    let mut bad = original.clone();
    bad.entry = 3;
    cases.push(bad);
    let mut bad = original.clone();
    bad.components.clear();
    cases.push(bad);
    let mut bad = original.clone();
    bad.components[0].initial[0] = AffineBit::wire(64);
    cases.push(bad);
    let mut bad = original.clone();
    bad.components[0].layers[0].right.clear();
    cases.push(bad);
    let mut bad = original.clone();
    bad.components[0].layers[0].add[0] = AffineBit::wire(1);
    cases.push(bad);
    let mut bad = original.clone();
    bad.components[0].residual[0] = AffineBit::wire(65);
    cases.push(bad);
    let mut bad = original.clone();
    bad.components[0].right[0][0] = WordSource::Witness(1);
    cases.push(bad);
    let mut bad = original.clone();
    bad.components[0].right[0][0] = WordSource::Affine(vec![AffineBit::wire(64)]);
    cases.push(bad);
    for bad in cases {
        assert!(matches!(
            Verifier::new(&bad, DOMAIN),
            Err(Error::Description(_))
        ));
    }
}

#[test]
fn one_fixed_verifier_handles_changing_counts_and_public_shapes() {
    let program = program();
    let verifier = Verifier::new(&program, DOMAIN).unwrap();
    for (count, optional) in [(0, 0), (1, 0), (3, 0), (511, 0), (512, 0), (513, 0), (3, 1)] {
        let layout = verifier.layout(&statement(count, optional)).unwrap();
        assert_eq!((layout.x, layout.z), (11, 2));
        assert_eq!(
            layout.y,
            (count.max(1).next_power_of_two().ilog2()) as usize
        );
        assert_eq!(
            layout.words,
            1 + 3 * count as usize + 17 * optional as usize
        );
        assert_eq!(layout.offsets, [0, 1, 1 + 3 * count as usize]);
        assert_eq!(layout.stack_log, leanvm_verifier::MIN_STACKED_LOG);
        assert_eq!(layout.tuple_words, 5);
        assert_eq!(
            layout.depth,
            if optional != 0 {
                5
            } else if count != 0 {
                3
            } else {
                1
            }
        );
        if count == 3 && optional == 0 {
            assert_eq!(layout.operation_vars(), 4);
            assert_eq!(layout.product.blocks[0].unwrap().offset, 8);
            assert_eq!(layout.product.blocks[1].unwrap().offset, 0);
            assert!(layout.product.blocks[2].is_none());
        }
    }
    let mut public = statement(3, 0);
    public.log_inv_rate = 4;
    public.public_input = vec![0; 8];
    assert_eq!(verifier.layout(&public).unwrap().tuple_words, 10);
    public.initial_ram = vec![vec![0; 12]];
    public.final_ram = vec![vec![0; 12]];
    assert_eq!(verifier.layout(&public).unwrap().tuple_words, 14);
}

#[test]
fn fixed_verifier_still_checks_each_statements_metadata() {
    let program = program();
    let verifier = Verifier::new(&program, DOMAIN).unwrap();
    let original = statement(3, 0);
    let mut cases = vec![];
    let mut bad = original.clone();
    bad.counts.pop();
    cases.push(bad);
    let mut bad = original.clone();
    bad.counts.push(0);
    cases.push(bad);
    let mut bad = original.clone();
    bad.counts[0] = 0;
    cases.push(bad);
    for rate in [0, 5] {
        let mut bad = original.clone();
        bad.log_inv_rate = rate;
        cases.push(bad);
    }
    let mut bad = original.clone();
    bad.final_ram = vec![vec![0]];
    cases.push(bad);
    let mut bad = original.clone();
    bad.initial_ram = vec![vec![0; 2]];
    bad.final_ram = vec![vec![0]];
    cases.push(bad);
    let mut bad = original.clone();
    bad.read_once.pop();
    cases.push(bad);
    let mut bad = original.clone();
    bad.counts[2] = u32::MAX;
    cases.push(bad);
    for bad in cases {
        assert!(matches!(verifier.layout(&bad), Err(Error::Statement(_))));
    }
    // A rejected statement must not affect later layouts using this verifier.
    assert_eq!(verifier.layout(&original).unwrap().words, 10);
}
