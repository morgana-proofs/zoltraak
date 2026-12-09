module

public import RCSModel.AbstractPermCS
public import RCSModel.R1CSKeccakPermCS.WordEncoding
public import ArkLib.Data.Fin.Tuple.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Log
public import VCVio.Algorithms.Keccak

/-!
# R1CS and Keccak permutation constraint systems

An R1CS component checks Boolean and field constraints on one binary witness. A Keccak
component checks a Keccak-f[1600] call. Both communicate through the same permutation bus.

`Program.Accepts` is the statement relation for the planned correctness theorem for the Rust
verifier. `Program.toAbstract` interprets the components as local relations in `AbstractPermCS`.
`Program.Accepts.toAbstract` shows that concrete acceptance gives a balanced abstract trace.

`R1csMatrices.Holds` gives the rowwise constraint checked on each witness. The affine maps
L and R give the sent and received words. `word_to_F128_injective` ensures that a field
value binds at most one word.
-/

@[expose] public section

namespace RCSModel.R1CSKeccakPermCS

variable {bus_words : ℕ}

/-- An affine matrix has one linear form and one constant per output row. -/
structure AffineMatrix (Row Col F : Type*) where
  linear : Matrix Row Col F
  constant : Row → F

def AffineMatrix.eval {Row Col F : Type*} [Fintype Col] [Semiring F]
    (M : AffineMatrix Row Col F) (z : Col → F) : Row → F :=
  M.linear.mulVec z + M.constant

structure R1csMatrices (F : Type*) (rows wires : ℕ) where
  A : AffineMatrix (Fin rows) (Fin wires) F
  B : AffineMatrix (Fin rows) (Fin wires) F
  C : AffineMatrix (Fin rows) (Fin wires) F

/-- Each row checks A(z) times B(z) equals C(z). Vector multiplication is pointwise. -/
def R1csMatrices.Holds {F : Type*} [CommSemiring F] {rows wires : ℕ}
    (m : R1csMatrices F rows wires) (z : Fin wires → F) : Prop :=
  m.A.eval z * m.B.eval z = m.C.eval z

structure R1csComponent (bus_words : ℕ) where
  /-- Number of bit-represented F₂ elements in one instance's witness. -/
  witnessBits : ℕ
  /-- Number of constraints in the Boolean R1CS. Each Boolean matrix produces one F₂ bit per row. -/
  bitRows : ℕ
  /-- Number of constraints in the field R1CS. Each field matrix produces one F128 element per row. -/
  fieldRows : ℕ
  boolean : R1csMatrices (ZMod 2) bitRows witnessBits
  field : R1csMatrices F128 fieldRows witnessBits
  n_send : ℕ
  n_receive : ℕ
  /-- One row per (send slot, word in the message). -/
  L : AffineMatrix (Fin n_send × Fin bus_words) (Fin witnessBits) F128
  /-- One row per (receive slot, word in the message). -/
  R : AffineMatrix (Fin n_receive × Fin bus_words) (Fin witnessBits) F128

/-- Interpret both R1CS checks and all ports on a single witness for this visit. -/
def R1csComponent.toAbstract (c : R1csComponent bus_words) :
    AbstractPermCS.Component (Message bus_words) where
  n_send := c.n_send
  n_receive := c.n_receive
  relation p := ∃ z : Frame c.witnessBits,
    c.boolean.Holds z ∧ c.field.Holds z.toField ∧
    (c.L.eval z.toField = fun (slot, word) => word_to_F128 (p.send slot word)) ∧
    (c.R.eval z.toField = fun (slot, word) => word_to_F128 (p.receive slot word))

/-- One receipt carries tag 0, the callee ID, 25 input lanes, then 25 output lanes. -/
def keccakComponent (id : UInt64) (_fits : 52 ≤ bus_words) :
    AbstractPermCS.Component (Message bus_words) where
  n_send := 0
  n_receive := 1
  relation p := ∃ input output : Fin 25 → UInt64,
    Array.ofFn output = VCVio.Algorithms.Keccak.f1600 (Array.ofFn input) ∧
    p.receive 0 = Fin.rightpad bus_words 0 (Fin.cons 0 (Fin.cons id (Fin.append input output)))

inductive Component (bus_words : ℕ) where
  | r1cs (component : R1csComponent bus_words)
  | keccak (fits : 52 ≤ bus_words)

/-- The witness and target sizes are measured in field elements per component instance.
Each logarithmic width `k` is a number of binary index bits and gives space for `2 ^ k` entries. -/
structure ProgramConfig where
  /-- Bit-represented witness. Each input position holds one F₂ element shared by the Boolean
  and field matrices. For example, a width of 6 admits 64 witness bits. -/
  log_max_witness_bits : ℕ
  /-- Shared target row index. Each row holds one field element per channel.
  A′, B′, C′ produce bit-represented F₂ elements. A, B, C produce word-represented F128 elements
  (two 64-bit words each). L and R each bind one word-represented F64 element per active row. -/
  log_max_target_rows : ℕ
  /-- Word-represented message. Exact number of F64 elements in each padded send or receive
  message, one 64-bit word per element. The permutation verifier samples one γ per word position
  and uses the same coefficients for every message. -/
  bus_words : ℕ
  /-- Binary index of a visit to a fixed component. With `k` index bits, the trace may choose
  any number of visits from zero through `2 ^ k` for each component. -/
  log_max_instances_per_component : ℕ
  /-- Binary index of a component type. With `k` index bits, a program may declare up to
  `2 ^ k` distinct components. A call carries the selected ID in one 64-bit message word. -/
  log_max_components : ℕ

/-- Binary word-index width within a message slot. For 52 message words it is 6,
giving a stride of 64 rows between successive slots in L or R. -/
def ProgramConfig.log_bus_words (cfg : ProgramConfig) : ℕ := Nat.clog 2 cfg.bus_words

/-- An R1CS channel indexes the target by constraint row. L and R each use
`slot * stride + word`, with the word stride rounded up to a power of two.
The fixed Keccak output state occupies 1600 bit positions starting at 2^12. -/
def Component.Fits (cfg : ProgramConfig) (c : Component cfg.bus_words) : Prop :=
  let witness_bits := 2 ^ cfg.log_max_witness_bits
  let target_rows := 2 ^ cfg.log_max_target_rows
  let stride := 2 ^ cfg.log_bus_words
  match c with
  | .r1cs r =>
    r.witnessBits ≤ witness_bits ∧
    max r.bitRows r.fieldRows ≤ target_rows ∧
    max r.n_send r.n_receive * stride ≤ target_rows
  | .keccak _ => 2 ^ 12 + 1600 ≤ witness_bits ∧ stride ≤ target_rows

/-- Component IDs index the fixed components. The configuration bounds the program and its traces. -/
structure Program (cfg : ProgramConfig) where
  n_components : Fin (2 ^ cfg.log_max_components + 1)
  components : Fin n_components → Component cfg.bus_words
  components_fit : ∀ i, (components i).Fits cfg
  ids_fit : n_components.val ≤ UInt64.size

/-- The public sends and receives are multisets of messages at the program's bus width. -/
abbrev Statement (cfg : ProgramConfig) := AbstractPermCS.Statement (Message cfg.bus_words)

variable {cfg : ProgramConfig}

/-- Interpret the program's components as abstract local relations at the same component IDs. -/
def Program.toAbstract (p : Program cfg) :
    AbstractPermCS.Program (Message cfg.bus_words) p.n_components :=
  fun i => match p.components i with
    | .r1cs c => c.toAbstract
    | .keccak width => keccakComponent (UInt64.ofNatLT i.val (lt_of_lt_of_le i.isLt p.ids_fit)) width

/-- A public statement is accepted when a trace satisfies the interpreted component relations
and message balance within the configured per-component visit bound. -/
def Program.Accepts (p : Program cfg) (s : Statement cfg) : Prop :=
  AbstractPermCS.AcceptsWithin p.toAbstract (2 ^ cfg.log_max_instances_per_component) s

/-- Forgetting the visit bound gives an accepting trace for the same public statement. -/
theorem Program.Accepts.toAbstract {p : Program cfg} {s : Statement cfg} (h : p.Accepts s) :
    AbstractPermCS.Accepts p.toAbstract s :=
  AbstractPermCS.AcceptsWithin.accepts h

end RCSModel.R1CSKeccakPermCS
