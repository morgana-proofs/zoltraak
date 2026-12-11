# Writing programs in the typed DSL

The DSL builds a component’s proof relation, its left and right permutation
tuples, and the witness computation that fills its committed frame. The
bundled backend uses 64-bit words, little-endian bit indices, and two words
per extension-field element.

Put reusable components and bundles under [`src/programs`](../programs).
An executable selects its registry and entrypoint and binds the compiled
witness kernels. The XMSS example keeps those choices in
[`program.rs`](../../examples/xmss/program.rs), with fixtures and timings in
[`harness.rs`](../../examples/xmss/harness.rs) and the wiring in
[`main.rs`](../../examples/xmss/main.rs).

## Build and execute a component

Reusable inline subcircuits provide aligned matrix patches inside one component.
Build a local definition once and wrap it in `dsl::Subcircuit::new`. Instantiate it
with `Builder::subcircuit`, or use the typed builder's `subcircuit::<I, O>` method.
`Subcircuit::word_and`, `Subcircuit::add32`, and `Subcircuit::mul64` reuse the
ordinary elementary operation definitions.

```rust
use rcs::dsl::{Builder, Subcircuit};

let and = Subcircuit::word_and();
let mut b = Builder::new(2);
let first = b.subcircuit(&and, &[b.input(0), b.input(1)])[0];
let second = b.subcircuit(&and, &[first, b.input(0)])[0];
let definition = b.finish(&[second]);
```

Each instance copies and constrains its input words. Its local frame and its
Boolean and field row ranges are padded to powers of two. They align in the
matrix's source and row coordinates. For a native block following a prefix
of `p` Boolean words, physical word `w` has source coordinate `w + 63*p`.
Pure field subcircuits keep native word columns and use one field equation per
argument copy. A bit consumer promotes the local frame to Boolean columns.
Subcircuits use local operations and have no calls, advice, ports, or nested
subcircuit instances. The containing component keeps its ordinary call API,
and unrelated registers retain the usual compaction and native word layout.
The compiler records the final physical word and row ranges as decomposition
hints. Matrix entries determine the coefficients of every resulting patch.

This example defines a component that extracts the low bit of a word and an
entrypoint that calls it. Save it as `examples/low_bit.rs` and run
`cargo run --example low_bit` from the repository root.

```rust
use rcs::dsl::typed::{ComponentBuilder, Config, component};
use rcs::{component_registry, id, program_registry};

#[component(inputs = 1)]
fn low_bit<'scope>(b: &mut impl ComponentBuilder<'scope, 64, Config>) {
    let [input] = b.input_words();
    let [mask] = b.constant_words([1]);
    let [result] = b.and_words([&input], [&mask]);
    b.receive(&[result]);
}

#[component(inputs = 1)]
fn entry<'scope>(b: &mut impl ComponentBuilder<'scope, 64, Config>) {
    let args = b.input_words::<1>();
    let result = b.call::<1>(&id!(low_bit), &args);
    b.receive(&result);
}

component_registry!(COMPONENTS: [
    entry,
    low_bit,
]);
program_registry!(COMPONENTS);

fn main() -> rcs::Result<()> {
    let program = PROGRAM_REGISTRY.target(entry::ID).compile(false, vec![])?;
    let run = program.run(program.source.entry, &[5], |_, _, _, _| {
        panic!("unexpected named advice")
    })?;
    assert_eq!(run.outputs, vec![1]);

    let rust = program.rust_witness(0, &PROGRAM_REGISTRY.names::<2>())?;
    assert!(rust.contains("witness_low_bit"));
    Ok(())
}
```

`inputs = 1` declares one packed input word. For a callable component, these
are the words in the caller’s argument slice, in order. The target ID,
results, and advice are separate. In this backend, `input_fields::<1>()`
consumes two words and `input_bits::<1>()` consumes one word and constrains it
to a bit. The builder consumes inputs in the order they are declared.

A component can take just its typed builder. If its constraints depend on
build-time configuration, declare that parameter before the builder.
The macro generates the `Component` implementation and
exposes the symbolic identity as `foo::ID`. Cell handles belong to the
component that created them. Pass those handles and the builder to ordinary
Rust helpers, and use calls or ports to pass values between components.

The [`ComponentBuilder` trait](typed.rs) lists the operations. `xor_words`,
`add_words32`, and `assert_words_unsigned` work on packed words. Use
`word_bit` or `word2bits` for bit constraints, and `pack_bits` or `bits2word`
to assemble bits into words. Use `words2field` and `field2words` for the
packed field representation, and `mul_fields` or the affine field methods
for field constraints. Most of these operations accept fixed-size arrays so
one call can operate on several cells.

## Calls and ports

- `b.call::<N>(&target, &args)` requests a callee with `N` result words and
  records the call tuple on the left. XMSS’s local `invoke` helper wraps this
  method.
- `b.assert_call(&target, &args, &expected)` schedules the call and puts
  `expected` in the left tuple. The callee's right tuple binds the actual
  outputs to those words through the permutation argument.
- `b.receive(&outputs)` declares the component’s outputs and adds the matching
  incoming call tuple. `b.return_words(&outputs)` declares outputs for a
  component that supplies its own permutation ports.
- `send_tagged` adds a left tuple and `receive_tagged` adds a right tuple.
  Both sides must agree on the tag, field order, and shape. Use `affine_words`
  with `left_mat` and `right_mat` when you need to supply the tuple directly.

For production examples see [the XMSS call helpers](../programs/xmss_dsl/circuit.rs)
and [the recursive partition](../programs/aggregate/partition.rs).

## Bundle and link components

Keep ordinary Rust helpers unannotated. Several registered functions can
call the same helper while retaining their own identities. The compiler
uses the generated `Component` implementation as its typed build contract.

A native component can declare `#[component(inputs = N)]` on a constructor
that returns a `NativeDefinition`. The declared input width must match the
native argument projection. See the
[Keccak-f registration](../programs/xmss_dsl/circuit.rs).

A library can export a reusable bundle using `component_registry!`. A program
chooses a complete registry and then selects its root. The XMSS example does
this with its exported bundle and symbolic entrypoint.

```rust
use rcs::program_registry;
use rcs::programs::xmss_1_layer::{COMPONENTS, ENTRY, XmssProgram};

program_registry!(COMPONENTS);

pub fn definition() -> rcs::Result<XmssProgram> {
    XmssProgram::from_target(PROGRAM_REGISTRY.target(ENTRY))
}
```

A registry entry is `component`, `component as symbol`, or
`component as symbol = 7`. The alias controls the emitted name. The number
pins the ID in the dense component table. Use `...BUNDLE,` to flatten a nested
bundle at that point in the list. The named declaration uses a `bool`
registry configuration. For a different configuration type, use the
expression form `component_registry!(entry, callee,)` in a typed `const`.
The linker checks pin conflicts and reports named components missing from the
selected registry. The shipped XMSS witness wrapper also checks that the
selected target matches the fixed layout expected by its generated kernels.

Inside a registry-linked component use `id!(callee)` as the call target.
It resolves in the registry passed to `.target(...).compile(...)` and creates
a constant circuit word. Use `literal_id!(callee)` to get a `usize` from the
program registry in scope, or `literal_id!(linked callee)` when the lowering
code itself needs the numeric ID, for example to build a lookup table.
Import aliases work because both macros use the component’s symbolic
`::ID`. The executable chooses the registry independently of the component
definitions. Generated kernels use the IDs resolved during code generation.

## Supply witness code

Choose the witness interface based on where the value comes from.

| Interface | Use it for |
| --- | --- |
| `witness_advice!` and `static_advice` | A fixed-arity Rust computation on wire values. The function body is emitted into the witness module and called directly by compiled kernels. Paths in its body must resolve from that module. |
| `advice_words::<N>("site", &args)` | Values from the application, such as a signature’s private data. The generated kernel asks the host’s `NativeHost::advice` for exactly `N` words. See the [XMSS host](../programs/xmss_dsl/witness.rs). |
| `NativeDefinition::from_relation` and `native_witness!` | A component with a prebuilt relation, an input and output projection, and a Rust function that returns its frame. See [Keccak-f](../programs/xmss_dsl/circuit.rs). |

For example, define a compiled advice function at module scope.

```rust
rcs::witness_advice! {
    fn low_bit_advice(input: [u64; 1]) -> [u64; 1] {
        [input[0] & 1]
    }
}
```

Inside the component, bind its result to the constrained computation.

```rust
let [advised] = b.static_advice(low_bit_advice, [&input]);
let [mask] = b.constant_words([1]);
let [expected] = b.and_words([&input], [&mask]);
b.assert_words_equal(&[advised], &[expected]);
```

Advice supplies values to the witness computation. Add constraints for every
property the proof needs to enforce about them. Tagged tuples can bind
application data to the rest of the program.

Generated runners use [`NativeHost`](../../witness-runtime/src/lib.rs) for
named advice, calls outside the emitted group, and frame collection. A
frame contains committed words in the layout selected by the relation and
ports. Intermediate witness registers stay internal to the computation.
You can inspect dependencies with `program.witness_graph(id)`. The interpreter
can run components with named host advice. Components that use `static_advice`
require the compiled witness code.

## Generate and run

For the shipped programs, regenerate `.local/witness/` with the
[codegen command in the root README](../../README.md#regenerate-the-witness-generators).
For a new program, add its registry and target to the codegen driver
[`examples/program_domain.rs`](../../examples/program_domain.rs), or emit a
contiguous kernel group with `rust_witness` as in the first example. Generated
functions carry comments pointing to the source that lowered the component.

The XMSS executable attaches both compiled entrypoints to the definition from
the registry example above.

```rust
pub fn program() -> rcs::Result<XmssProgram> {
    Ok(definition()?.with_witness(
        |host, args| zoltraak_witness::xmss_1_layer::witness_verify_signature(host, args),
        |id, host, args| zoltraak_witness::xmss_batch::run(id, host, args),
    ))
}
```

The harness calls `solve` to produce the statement, commitment header, and
packed witness words. It passes those to the verifier key's `prove_owned`
method and checks the resulting proof with `verify`.

Run the shipped single-layer XMSS harness from the repository root.

```sh
cargo run --locked --release --example xmss -- --known-answers --repeats 1
```

Add `--solve-only` to execute the witness generator and pack its frames.
The regular run also proves and verifies the result.
