//! Export the concrete permutation constraint system, independently of proof bytes.
use rcs::description::{AffineBit, FieldRow, Relation, WordSource};
use serde::Serialize;
use std::io::Write;

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Config {
    log_max_witness_bits: u32,
    log_max_target_rows: u32,
    bus_words: usize,
    log_max_instances_per_component: u32,
    log_max_components: u32,
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum Component<'a> {
    Keccak,
    #[serde(rename_all = "camelCase")]
    R1cs {
        witness_words: u32,
        bit_words: u32,
        boolean: Vec<[&'a AffineBit; 3]>,
        native: &'a [FieldRow],
        sends: &'a [Vec<WordSource>],
        receives: &'a [Vec<WordSource>],
    },
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Program<'a> {
    version: u32,
    source_version: u32,
    entry: u32,
    native_verifier: NativeKey,
    config: Config,
    components: Vec<Component<'a>>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct NativeKey {
    program_id: [u64; 4],
    tensor_dimension: usize,
}

fn ceil_log(n: u64) -> u32 {
    u64::BITS - n.max(1).saturating_sub(1).leading_zeros()
}

fn export(
    source: &rcs::Program,
    instance_bits: u32,
) -> Result<Program<'_>, Box<dyn std::error::Error>> {
    source.validate()?;
    let key = rcs::Verifier::new(rcs::verifier::Program::from_rcs(
        source,
        rcs::verifier::Profile {
            boolean: rcs::verifier::BooleanBackend::Rmfe16,
            ..Default::default()
        },
    )?);
    let bus_words = source
        .components
        .iter()
        .flat_map(|c| c.left.iter().chain(&c.right))
        .map(Vec::len)
        .max()
        .unwrap_or(0)
        .max(2);
    let stride = bus_words
        .checked_next_power_of_two()
        .ok_or("message stride overflow")?;
    let mut witness_bits = 0u64;
    let mut target_rows = 0u64;
    let mut components = Vec::new();
    for component in &source.components {
        if component.is_keccak() {
            witness_bits = witness_bits.max(4096 + 1600);
            target_rows = target_rows.max(stride as u64);
            components.push(Component::Keccak);
            continue;
        }
        witness_bits = witness_bits.max(u64::from(component.witness_words) * 64);
        let (bit_words, native) = match &component.relation {
            Relation::FieldR1cs { rows } => (0, rows.as_slice()),
            Relation::MixedR1cs {
                boolean_words,
                rows,
                ..
            } => (*boolean_words, rows.as_slice()),
            _ => (component.witness_words, &[][..]),
        };
        let boolean: Vec<_> = component.local_r1cs().map_or_else(Vec::new, |layer| {
            layer
                .left
                .iter()
                .zip(&layer.right)
                .zip(&layer.add)
                .map(|((a, b), c)| [a, b, c])
                .collect()
        });
        target_rows = target_rows.max(boolean.len().max(native.len()) as u64);
        let slots = component.left.len().max(component.right.len()) as u64;
        target_rows = target_rows.max(
            slots
                .checked_mul(stride as u64)
                .ok_or("port dimension overflow")?,
        );
        components.push(Component::R1cs {
            witness_words: component.witness_words,
            bit_words,
            boolean,
            native,
            sends: &component.left,
            receives: &component.right,
        });
    }
    Ok(Program {
        version: 1,
        source_version: source.version,
        entry: source.entry,
        native_verifier: NativeKey {
            program_id: key.program_id().words(),
            tensor_dimension: key.program().tensor_dimension(),
        },
        config: Config {
            log_max_witness_bits: ceil_log(witness_bits),
            log_max_target_rows: ceil_log(target_rows),
            bus_words,
            log_max_instances_per_component: instance_bits,
            log_max_components: ceil_log(source.components.len() as u64),
        },
        components,
    })
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let mut input = args
        .next()
        .ok_or("usage: extract_permcs [--native] <xmss|aggregate|source.json> [instance_bits]")?;
    let native = input == "--native";
    if native {
        input = args.next().ok_or("--native requires a program")?;
    }
    let instance_bits = args
        .next()
        .map(|n| n.parse::<u32>())
        .transpose()?
        .unwrap_or(24);
    if instance_bits > 32 || args.next().is_some() {
        return Err("instance_bits must be at most 32, with no extra arguments".into());
    }
    let source = match input.as_str() {
        "xmss" => rcs::programs::xmss_1_layer::program()?,
        "aggregate" => rcs::programs::aggregate::program()?,
        path => rcs::Program::from_json(&std::fs::read_to_string(path)?)?,
    };
    let bytes = if native {
        serde_json::to_vec(&rcs::verifier::Program::from_rcs(
            &source,
            rcs::verifier::Profile {
                boolean: rcs::verifier::BooleanBackend::Rmfe16,
                ..Default::default()
            },
        )?)?
    } else {
        serde_json::to_vec(&export(&source, instance_bits)?)?
    };
    let digest = rcs::Digest(keccak256::hash(&bytes)).words();
    eprintln!(
        "artifact digest {} {} {} {}",
        digest[0], digest[1], digest[2], digest[3]
    );
    std::io::stdout().lock().write_all(&bytes)?;
    Ok(())
}
