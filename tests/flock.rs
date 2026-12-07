#![cfg(feature = "flock")]
//! The Flock backend on the call, read-once and RAM semantics of the tiled tests.
use rcs::compiler::{ComponentBuilder, Word};
use rcs::flock::Flock;
use rcs::{Program, Statement};

fn program(components: Vec<rcs::Component>) -> Program {
    Program {
        version: rcs::PROTOCOL_VERSION,
        entry: 0,
        components,
    }
}

#[test]
fn calls_and_read_once_inputs() {
    let mut entry = ComponentBuilder::new(0, 0);
    for _ in 0..3 {
        entry.call(1, &[]);
    }
    let entry = entry.finish();
    let mut reader = ComponentBuilder::new(1, 0);
    let address = reader.allocate_word();
    let value = reader.allocate_word();
    reader.read_once(address, &[value]);
    let reader = reader.finish();
    let p = program(vec![entry.component.clone(), reader.component.clone()]);
    let s = Statement {
        counts: vec![1, 3],
        public_input: vec![],
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![vec![7], vec![11], vec![13]],
        log_inv_rate: 1,
    };
    let key = Flock::new(&p).unwrap();
    let mut frames = vec![vec![], vec![]];
    let mut args = entry.witness.allocate(&[]);
    entry.witness.complete(&mut args);
    frames[0].push(args);
    for (i, v) in [7, 11, 13].into_iter().enumerate() {
        let mut words = reader.witness.allocate(&[]);
        words[address.0 as usize] = i as u64;
        words[value.0 as usize] = v;
        reader.witness.complete(&mut words);
        frames[1].push(words);
    }
    let proof = key.prove(&s, &frames, vec![]).unwrap();
    key.verify(&s, &proof).unwrap();

    // A different public cell.
    let mut changed = s.clone();
    changed.read_once[0][0] ^= 1;
    assert!(key.verify(&changed, &proof).is_err());

    // A call to a component that does not exist.
    let mut missing = p.clone();
    missing.components[0].left[0][1] = rcs::description::WordSource::Constant(u64::MAX);
    let wrong = Flock::new(&missing).unwrap();
    let invalid = wrong.prove(&s, &frames, vec![]).unwrap();
    assert!(wrong.verify(&s, &invalid).is_err());

    // One cell read twice and another never.
    frames[1][1][address.0 as usize] = 0;
    frames[1][1][value.0 as usize] = 7;
    let duplicate = key.prove(&s, &frames, vec![]).unwrap();
    assert!(key.verify(&s, &duplicate).is_err());
}

#[test]
fn spice_access_then_read() {
    let mut builder = ComponentBuilder::new(0, 2);
    let address = builder.allocate_bits(32);
    let previous = builder.allocate_bits(32);
    let read = builder.allocate_word();
    let write = builder.allocate_word();
    let t1 = builder.ram_access(Word(0).low32(), previous, address, &[read], &[write]);
    let t2 = builder.ram_read(t1, t1, address, &[write]);
    for i in 0..32 {
        builder.assert_zero(t2.bit(i).xor(Word(1).low32().bit(i)));
    }
    let compiled = builder.finish();
    let p = program(vec![compiled.component.clone()]);
    let s = Statement {
        counts: vec![1],
        public_input: vec![0, 2],
        initial_ram: vec![vec![7]],
        final_ram: vec![vec![9]],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let mut words = compiled.witness.allocate(&s.public_input);
    address.write(&mut words, 0);
    previous.write(&mut words, 0);
    words[read.0 as usize] = 7;
    words[write.0 as usize] = 9;
    compiled.witness.complete(&mut words);
    let key = Flock::new(&p).unwrap();
    let proof = key.prove(&s, &[vec![words]], vec![2]).unwrap();
    key.verify(&s, &proof).unwrap();
    let mut wrong = s.clone();
    wrong.final_ram[0][0] = 8;
    assert!(key.verify(&wrong, &proof).is_err());
    let mut time = proof.clone();
    time.final_times[0] = 1;
    assert!(key.verify(&s, &time).is_err());
}

#[test]
fn keccak_component_matches_the_permutation() {
    let mut entry = ComponentBuilder::new(0, 50);
    let args: Vec<Word> = (0..50).map(Word).collect();
    entry.call(1, &args);
    let entry = entry.finish();
    let p = program(vec![
        entry.component.clone(),
        rcs::programs::keccak::callable_permutation(1),
    ]);
    let mut state: [u64; 25] =
        std::array::from_fn(|i| 0x9e37_79b9_7f4a_7c15u64.wrapping_mul(i as u64 + 1));
    let input = state;
    keccak256::keccak_f(&mut state);
    let call: Vec<u64> = input.iter().chain(&state).copied().collect();
    let s = Statement {
        counts: vec![1, 1],
        public_input: call.clone(),
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let mut words = entry.witness.allocate(&call);
    entry.witness.complete(&mut words);
    let frame: Vec<u64> = state.iter().chain(&input).copied().collect();
    let key = Flock::new(&p).unwrap();
    let frames = vec![vec![words], vec![frame]];
    let proof = key.prove(&s, &frames, vec![]).unwrap();
    key.verify(&s, &proof).unwrap();
    println!("keccak proof bytes: {}", proof.size());

    // A wrong output lane in the public call.
    for lane in [25, 37, 49] {
        let mut wrong = s.clone();
        wrong.public_input[lane] ^= 1 << 17;
        assert!(key.verify(&wrong, &proof).is_err());
        let mut words = entry.witness.allocate(&wrong.public_input);
        entry.witness.complete(&mut words);
        let mut frames = frames.clone();
        frames[0] = vec![words];
        let forged = key.prove(&wrong, &frames, vec![]).unwrap();
        assert!(key.verify(&wrong, &forged).is_err());
    }
}

#[allow(dead_code)]
#[path = "../examples/support/xmss_fixture.rs"]
mod fixture;

#[test]
fn xmss_batch_through_flock() {
    use rcs::programs::xmss::XmssProgram;
    let model = XmssProgram::new().unwrap();
    let key = Flock::new(&model.program).unwrap();
    let (claims, signatures): (Vec<_>, Vec<_>) = fixture::batch_from(0, 4).into_iter().unzip();
    let (statement, frames) = model.solve_frames(&claims, &signatures).unwrap();
    let start = std::time::Instant::now();
    let proof = key.prove(&statement, &frames, vec![]).unwrap();
    println!(
        "xmss x4 prove {:?}, {} bytes",
        start.elapsed(),
        proof.size()
    );
    let start = std::time::Instant::now();
    key.verify(&statement, &proof).unwrap();
    println!("xmss x4 verify {:?}", start.elapsed());
    let mut other = statement.clone();
    other.read_once[2][5] ^= 1;
    assert!(key.verify(&other, &proof).is_err());
}

#[test]
fn xmss_vectors_through_flock() {
    use rcs::programs::xmss::XmssProgram;
    let model = XmssProgram::new().unwrap();
    let key = Flock::new(&model.program).unwrap();
    let directory = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/xmss");
    let mut cases = std::fs::read_dir(&directory)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .filter(|s| s.starts_with("verify_"))
        .collect::<Vec<_>>();
    cases.sort();
    let mut checked = 0;
    for case in cases {
        let text = std::fs::read_to_string(directory.join(&case).join("data.yaml")).unwrap();
        let expected = text.lines().any(|line| line == "output: true");
        let Ok((claim, signature)) = fixture::decode(&case) else {
            assert!(!expected, "{case}");
            continue;
        };
        let (statement, frames) = model.solve_frames(&[claim], &[signature]).unwrap();
        let accepted = key
            .prove(&statement, &frames, vec![])
            .is_ok_and(|proof| key.verify(&statement, &proof).is_ok());
        assert_eq!(accepted, expected, "{case}");
        checked += 1;
    }
    assert!(
        checked >= 30,
        "expected the full-length XMSS verification corpus"
    );
}

/// One component: bit 0 of the first argument must be zero, bits 1 and 2 must
/// not both be set, and the second argument is the first one shifted left.
fn checked_shift() -> rcs::compiler::CompiledComponent {
    use rcs::description::{AffineBit, WordSource};
    let mut b = ComponentBuilder::new(0, 2);
    let x = Word(0).bits();
    b.assert_zero(x.bit(0));
    b.assert_product_zero(x.bit(1), x.bit(2));
    // An odd-length tuple with a bitwise source: [3, x << 1, y] is sent and received.
    let shifted = WordSource::Affine(
        std::iter::once(AffineBit::default())
            .chain((0..63).map(|i| x.bit(i)))
            .collect(),
    );
    b.call_sources(WordSource::Constant(0), &[]);
    let mut compiled = b.finish();
    compiled.component.left[0] = vec![WordSource::Constant(3), shifted, Word(1).source()];
    compiled.component.right.push(vec![
        WordSource::Constant(3),
        Word(1).source(),
        Word(1).source(),
    ]);
    compiled
}

#[test]
fn assertions_and_bitwise_tuples() {
    let compiled = checked_shift();
    let key = Flock::new(&program(vec![compiled.component.clone()])).unwrap();
    let run = |x: u64, y: u64| {
        let s = Statement {
            counts: vec![1],
            public_input: vec![x, y],
            initial_ram: vec![],
            final_ram: vec![],
            read_once: vec![],
            log_inv_rate: 1,
        };
        let mut words = compiled.witness.allocate(&s.public_input);
        compiled.witness.complete(&mut words);
        key.prove(&s, &[vec![words]], vec![])
            .is_ok_and(|proof| key.verify(&s, &proof).is_ok())
    };
    assert!(run(0b1010, 0b10100));
    assert!(run(0b0100, 0b01000));
    // The sent tuple is not the received one.
    assert!(!run(0b1010, 0b10101));
    // Bit 0 is set.
    assert!(!run(0b1011, 0b10110));
    // Bits 1 and 2 are both set. The prover refuses, and still works afterwards.
    assert!(!run(0b0110, 0b01100));
    assert!(run(0b1010, 0b10100));
}
