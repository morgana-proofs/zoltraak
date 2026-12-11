module

public import RCSModel.R1CSKeccakPermCS
public import Lean.Data.Json.FromToJson.Basic
public import Lean.Data.Json.Parser

/-! Concrete matrix descriptions emitted by `examples/extract_permcs.rs`.
The source word coordinates remain compressed. Their interpretation supplies
the bit-column coefficients of the concrete permutation constraint system. -/

@[expose] public section
namespace RCSModel.Extraction.PermCS

open Lean RCSModel.R1CSKeccakPermCS

structure BitForm where
  constant : Bool := false
  terms : Array Nat := #[]
  deriving Inhabited, FromJson, DecidableEq

abbrev Coefficient := Nat × Nat

structure NativeForm where
  constant : Coefficient := (0, 0)
  terms : Array (Nat × Coefficient) := #[]
  deriving Inhabited, FromJson, DecidableEq

inductive PortWord where
  | witness (word : Nat)
  | constant (value : Nat)
  | affine (bits : Array BitForm)
  deriving Inhabited, DecidableEq

instance : FromJson PortWord where
  fromJson? value := do
    match value.getObjVal? "witness" with
    | .ok word => return .witness (← fromJson? word)
    | .error _ => match value.getObjVal? "constant" with
      | .ok word => return .constant (← fromJson? word)
      | .error _ => return .affine (← value.getObjValAs? (Array BitForm) "affine")

structure R1cs where
  witnessWords : Nat
  bitWords : Nat
  boolean : Array (Array BitForm)
  native : Array (Array NativeForm)
  sends : Array (Array PortWord)
  receives : Array (Array PortWord)
  deriving FromJson, DecidableEq

inductive Component where
  | r1cs (data : R1cs)
  | keccak
  deriving DecidableEq

instance : FromJson Component where
  fromJson? value := do
    match ← value.getObjValAs? String "kind" with
    | "keccak" => return .keccak
    | "r1cs" => return .r1cs (← fromJson? value)
    | _ => throw "unknown PermCS component kind"

instance : FromJson ProgramConfig where
  fromJson? value := do
    return {
      log_max_witness_bits := ← value.getObjValAs? Nat "logMaxWitnessBits"
      log_max_target_rows := ← value.getObjValAs? Nat "logMaxTargetRows"
      bus_words := ← value.getObjValAs? Nat "busWords"
      log_max_instances_per_component := ← value.getObjValAs? Nat "logMaxInstancesPerComponent"
      log_max_components := ← value.getObjValAs? Nat "logMaxComponents"
    }

structure NativeKey where
  programId : Array Nat
  tensorDimension : Nat
  deriving FromJson

def NativeKey.Valid (key : NativeKey) : Prop :=
  key.programId.size = 4 ∧ key.programId.all (· < 2^64) = true ∧
  4 ≤ key.tensorDimension ∧ key.tensorDimension ≤ 100

instance (key : NativeKey) : Decidable key.Valid := by
  unfold NativeKey.Valid
  infer_instance

structure EncodedProgram where
  version : Nat
  sourceVersion : Nat
  entry : Nat
  nativeVerifier : NativeKey
  config : ProgramConfig
  components : Array Component
  deriving FromJson

def BitForm.valid (bound : Nat) (form : BitForm) : Bool :=
  form.terms.all (fun i => i < bound && i < 2^32)

def coefficientValid (c : Coefficient) : Bool := c.1 < 2^64 && c.2 < 2^64

def NativeForm.valid (bound : Nat) (form : NativeForm) : Bool :=
  coefficientValid form.constant && form.terms.all (fun (i, c) => i < bound && i < 2^32 && coefficientValid c)

def PortWord.valid (words : Nat) : PortWord → Bool
  | .witness i => i < words
  | .constant w => w < 2^64
  | .affine bits => bits.size ≤ 64 && bits.all (BitForm.valid (64 * words))

def R1cs.WellFormed (cfg : ProgramConfig) (c : R1cs) : Prop :=
  64 * c.witnessWords ≤ 2^cfg.log_max_witness_bits ∧
  max c.boolean.size c.native.size ≤ 2^cfg.log_max_target_rows ∧
  max c.sends.size c.receives.size * 2^cfg.log_bus_words ≤ 2^cfg.log_max_target_rows ∧
  c.bitWords ≤ c.witnessWords ∧ c.witnessWords < 2^32 ∧
  c.boolean.all (fun row => row.size == 3 && row.all (BitForm.valid (64*c.bitWords))) = true ∧
  c.native.all (fun row => row.size == 3 && row.all
    (NativeForm.valid (64*c.bitWords + c.witnessWords-c.bitWords))) = true ∧
  (c.sends ++ c.receives).all (fun port =>
    port.size ≤ cfg.bus_words && port.all (PortWord.valid c.witnessWords)) = true

instance (cfg : ProgramConfig) (c : R1cs) : Decidable (c.WellFormed cfg) := by
  unfold R1cs.WellFormed
  infer_instance

def Component.WellFormed (cfg : ProgramConfig) : Component → Prop
  | .r1cs c => c.WellFormed cfg
  | .keccak => 52 ≤ cfg.bus_words ∧ 4096+1600 ≤ 2^cfg.log_max_witness_bits ∧
    2^cfg.log_bus_words ≤ 2^cfg.log_max_target_rows

instance (cfg : ProgramConfig) (c : Component) : Decidable (c.WellFormed cfg) := by
  cases c <;> unfold Component.WellFormed <;> infer_instance

def EncodedProgram.WellFormed (p : EncodedProgram) : Prop :=
  p.version = 1 ∧ p.sourceVersion = 14 ∧ p.entry < p.components.size ∧
  p.components.size ≤ 2^p.config.log_max_components ∧ p.components.size ≤ UInt64.size ∧
  p.nativeVerifier.Valid ∧ ∀ i : Fin p.components.size, (p.components[i]).WellFormed p.config

instance (p : EncodedProgram) : Decidable p.WellFormed := by
  unfold EncodedProgram.WellFormed
  infer_instance

structure CheckedProgram where
  data : EncodedProgram
  valid : data.WellFormed

/-- Parse source descriptions and check every array dimension, coefficient and column bound. -/
def decode (text : String) : Except String CheckedProgram := do
  let data : EncodedProgram ← (Json.parse text).bind fromJson?
  unless data.config.log_max_witness_bits ≤ 38 && data.config.log_max_target_rows ≤ 64 &&
    data.config.log_max_components ≤ 64 && data.config.log_max_instances_per_component ≤ 32 do
    throw "PermCS dimensions exceed the Rust wire widths"
  if valid : data.WellFormed then return ⟨data, valid⟩
  else throw "invalid concrete PermCS matrices or dimensions"

def coefficient (c : Coefficient) : F128 :=
  LeanVM.Parameters.E.ofLimbs (word_to_F64 c.1.toUInt64) (word_to_F64 c.2.toUInt64)

def basis (bit : Nat) : F128 := word_to_F128 (2^bit).toUInt64

def BitForm.linear (form : BitForm) (column : Nat) : ZMod 2 :=
  form.terms.toList.count column

def BitForm.affineConstant (form : BitForm) : ZMod 2 :=
  if form.constant then 1 else 0

/-- A compressed native word is expanded only at the requested bit column.
The Boolean prefix already indexes individual bits in the Rust source rows. -/
def NativeForm.linear (form : NativeForm) (bitWords column : Nat) : F128 :=
  (form.terms.toList.map fun (source, value) =>
    if source < 64*bitWords then
      if column = source then coefficient value else 0
    else if column / 64 = bitWords + source - 64*bitWords then
      coefficient value * basis (column % 64)
    else 0).sum

def PortWord.linear (word : PortWord) (column : Nat) : F128 :=
  match word with
  | .constant _ => 0
  | .witness source => if column / 64 = source then basis (column % 64) else 0
  | .affine bits => (bits.toList.zipIdx.map fun (form, bit) =>
      if form.terms.toList.count column % 2 = 1 then basis bit else 0).sum

def PortWord.affineConstant : PortWord → F128
  | .constant value => word_to_F128 value.toUInt64
  | .witness _ => 0
  | .affine bits => (bits.toList.zipIdx.map fun (form, bit) =>
      if form.constant then basis bit else 0).sum

def R1cs.booleanMatrix (c : R1cs) (side : Nat) :
    AffineMatrix (Fin c.boolean.size) (Fin (64*c.witnessWords)) (ZMod 2) where
  linear row column := ((c.boolean[row]).getD side {}).linear column.val
  constant row := ((c.boolean[row]).getD side {}).affineConstant

def R1cs.nativeMatrix (c : R1cs) (side : Nat) :
    AffineMatrix (Fin c.native.size) (Fin (64*c.witnessWords)) F128 where
  linear row column := ((c.native[row]).getD side {}).linear c.bitWords column.val
  constant row := coefficient ((c.native[row]).getD side {}).constant

def portMatrix (ports : Array (Array PortWord)) (words bus : Nat) :
    AffineMatrix (Fin ports.size × Fin bus) (Fin (64*words)) F128 where
  linear row column := ((ports[row.1]).getD row.2.val (.constant 0)).linear column.val
  constant row := ((ports[row.1]).getD row.2.val (.constant 0)).affineConstant

/-- All matrices address the same bit witness. Their sparse coefficients are
interpreted directly, including the affine columns and zero-padded bus words. -/
def R1cs.toConcrete (c : R1cs) (bus : Nat) : R1csComponent bus where
  witnessBits := 64*c.witnessWords
  bitRows := c.boolean.size
  fieldRows := c.native.size
  boolean := ⟨c.booleanMatrix 0, c.booleanMatrix 1, c.booleanMatrix 2⟩
  field := ⟨c.nativeMatrix 0, c.nativeMatrix 1, c.nativeMatrix 2⟩
  n_send := c.sends.size
  n_receive := c.receives.size
  L := portMatrix c.sends c.witnessWords bus
  R := portMatrix c.receives c.witnessWords bus

def Component.toConcrete (cfg : ProgramConfig) (c : Component) (valid : c.WellFormed cfg) :
    RCSModel.R1CSKeccakPermCS.Component cfg.bus_words :=
  match c, valid with
  | .r1cs c, _ => .r1cs (c.toConcrete cfg.bus_words)
  | .keccak, valid => .keccak valid.1

theorem Component.toConcrete_fits (cfg : ProgramConfig) (c : Component)
    (valid : c.WellFormed cfg) : (c.toConcrete cfg valid).Fits cfg := by
  cases c with
  | r1cs c => exact ⟨valid.1, valid.2.1, valid.2.2.1⟩
  | keccak => exact ⟨valid.2.1, valid.2.2⟩

private theorem Component.toConcrete_eq_r1cs (cfg : ProgramConfig) (c : Component)
    (valid : c.WellFormed cfg) (expected : R1cs) (identity : c = .r1cs expected) :
    c.toConcrete cfg valid = .r1cs (expected.toConcrete cfg.bus_words) := by
  subst c
  rfl

private theorem Component.toConcrete_eq_keccak (cfg : ProgramConfig) (c : Component)
    (valid : c.WellFormed cfg) (identity : c = .keccak) :
    ∃ fits, c.toConcrete cfg valid = .keccak fits := by
  subst c
  exact ⟨valid.1,rfl⟩

/-- The checked extracted artifact denotes an actual concrete PermCS program.
The artifact retains the source entry ID for constructing its public boundary. -/
def CheckedProgram.toConcrete (p : CheckedProgram) :
    RCSModel.R1CSKeccakPermCS.Program p.data.config := by
  rcases p.valid with ⟨_, _, _, count, ids, _, valid⟩
  exact {
    n_components := ⟨p.data.components.size, Nat.lt_succ_of_le count⟩
    components := fun i => (p.data.components[i]).toConcrete p.data.config (valid i)
    components_fit := fun i => Component.toConcrete_fits p.data.config _ (valid i)
    ids_fit := ids
  }

/-- A checked raw component identity identifies the component in the concrete
program, independently of the proofs carried by its checked decoder. -/
theorem CheckedProgram.component_eq (p : CheckedProgram)
    (i : Fin p.toConcrete.n_components) (expected : R1cs)
    (identity : p.data.components[i.val]? = some (.r1cs expected)) :
    p.toConcrete.components i = .r1cs (expected.toConcrete p.data.config.bus_words) := by
  have bound : i.val < p.data.components.size := i.isLt
  have raw : p.data.components[i.val] = .r1cs expected := by
    simpa only [Array.getElem?_eq_getElem bound, Option.some.injEq] using identity
  change (p.data.components[i.val]).toConcrete p.data.config _ = _
  exact Component.toConcrete_eq_r1cs p.data.config _ _ expected raw

theorem CheckedProgram.component_eq_keccak (p : CheckedProgram)
    (i : Fin p.toConcrete.n_components)
    (identity : p.data.components[i.val]? = some .keccak) :
    ∃ fits, p.toConcrete.components i = .keccak fits := by
  have bound : i.val < p.data.components.size := i.isLt
  have raw : p.data.components[i.val] = .keccak := by
    simpa only [Array.getElem?_eq_getElem bound, Option.some.injEq] using identity
  change ∃ fits, (p.data.components[i.val]).toConcrete p.data.config _ = .keccak fits
  exact Component.toConcrete_eq_keccak p.data.config _ _ raw

theorem CheckedProgram.accepts_toAbstract (p : CheckedProgram)
    (statement : RCSModel.R1CSKeccakPermCS.Statement p.data.config)
    (accepted : p.toConcrete.Accepts statement) :
    RCSModel.AbstractPermCS.Accepts p.toConcrete.toAbstract statement :=
  RCSModel.R1CSKeccakPermCS.Program.Accepts.toAbstract accepted

end RCSModel.Extraction.PermCS
