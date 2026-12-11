module

public import RCSModel.Extraction.PortLowering
public import RCSModel.Extraction.RecursiveStatement
public import RCSModel.Standalone.Json

/-! Independently recompile the sparse source relations and compare them with
the native key decoded from its own exact serialized bytes. -/

@[expose] public section
namespace RCSModel.Extraction.PermCS

open RCSModel.R1CSKeccakPermCS LeanVM.Parameters LeanVM.Protocol.Verifier
namespace NativeAgreement

deriving instance DecidableEq for RCSModel.Standalone.Entry

abbrev Entry := RCSModel.Standalone.Entry
abbrev Layout := RCSModel.Standalone.Component
abbrev Key := RCSModel.Standalone.Key

def emit (component channel row : Nat) (column : Option Nat) (value : F128) : List Entry :=
  if value = 0 then [] else [⟨⟨channel % 8, Nat.mod_lt _ (by decide)⟩,row,column,component,value⟩]

def bitAt (word : PortWord) (bit : Nat) : BitForm :=
  match word with
  | .constant value => ⟨value.testBit bit,#[]⟩
  | .witness source => ⟨false,#[64*source+bit]⟩
  | .affine rows => rows.getD bit {}

def constant (word : PortWord) : Nat :=
  match word with
  | .constant value => value
  | .witness _ => 0
  | .affine rows => rows.toList.zipIdx.foldl
      (fun acc (row,bit) => if row.constant then Nat.xor acc (2^bit) else acc) 0

structure Projection where
  whole : List Nat
  bits : List (Nat × Nat)

def columnMask (rows : Array BitForm) (column : Nat) : Nat :=
  rows.toList.zipIdx.foldl (fun mask (row,out) =>
    if row.terms.toList.count column % 2 = 1 then Nat.xor mask (2^out) else mask) 0

def sourceWords (rows : Array BitForm) : List Nat :=
  ((rows.toList.flatMap fun row => row.terms.toList.map (· / 64)).mergeSort).dedup

def projectWord (rows : Array BitForm) (source : Nat) : Projection :=
  let masks := (List.range 64).map fun bit => columnMask rows (64*source+bit)
  if masks.zipIdx.all (fun (mask,bit) => mask == 2^bit) then ⟨[source],[]⟩
  else ⟨[], masks.zipIdx.filterMap fun (mask,bit) =>
    if mask = 0 then none else some (64*source+bit,mask)⟩

def Projection.append (p q : Projection) : Projection :=
  ⟨p.whole ++ q.whole, p.bits ++ q.bits⟩

def projection : PortWord → Projection
  | .constant _ => ⟨[],[]⟩
  | .witness source => ⟨[source],[]⟩
  | .affine rows =>
    ((sourceWords rows).map (projectWord rows)).foldr Projection.append ⟨[],[]⟩

def mixedTerms (prefixWords : Nat) (word : PortWord) : List (Nat × Nat) :=
  let p := projection word
  (p.whole.flatMap fun source =>
    if source < prefixWords then (List.range 64).map fun bit => (64*source+bit,2^bit)
    else [(64*prefixWords + (source-prefixWords),1)]) ++ p.bits

def lowerPort (id channel row : Nat) (layout : Layout) (word : PortWord) : List Entry :=
  match layout.booleanWords with
  | some prefixWords =>
    (mixedTerms prefixWords word).flatMap (fun (column,value) =>
      emit id channel row (some column) (word_to_F128 value.toUInt64)) ++
    emit id channel row none (word_to_F128 (constant word).toUInt64)
  | none => match layout.view with
    | .word => match word with
      | .constant value => emit id channel row none (word_to_F128 value.toUInt64)
      | .witness column => emit id channel row (some column) 1
      | .affine _ => []
    | .bit =>
      ((List.range 64).flatMap fun bit =>
        (bitAt word bit).terms.toList.flatMap fun column =>
          emit id channel row (some column) (word_to_F128 (2^bit).toUInt64)) ++
      emit id channel row none (word_to_F128 (constant word).toUInt64)

def lowerNativeForm (id side row : Nat) (form : NativeForm) : List Entry :=
  emit id side row none (coefficient form.constant) ++
    form.terms.toList.flatMap (fun (column,value) => emit id side row (some column) (coefficient value))

def lowerBooleanForm (id side row : Nat) (form : BitForm) : List Entry :=
  (if form.constant then emit id (3+side) row none 1 else []) ++
    form.terms.toList.flatMap (fun column => emit id (3+side) row (some column) 1)

def lowerComponent (id stride : Nat) (source : R1cs) (layout : Layout) : List Entry :=
  let boolean := (List.range 3).flatMap fun side =>
    source.boolean.toList.zipIdx.flatMap fun (row,index) =>
      lowerBooleanForm id side index (row.getD side {})
  let native := source.native.toList.zipIdx.flatMap fun (row,index) =>
    row.toList.zipIdx.flatMap fun (form,side) => lowerNativeForm id side index form
  let ports := [(6,source.sends),(7,source.receives)].flatMap fun (channel,side) =>
    side.toList.zipIdx.flatMap fun (port,slot) =>
      port.toList.zipIdx.flatMap fun (word,index) => lowerPort id channel (slot*stride+index) layout word
  boolean ++ native ++ ports

def entries (source : CheckedProgram) (key : Key) : List Entry :=
  source.data.components.toList.zipIdx.flatMap fun (component,id) =>
    match component with
    | .keccak => []
    | .r1cs data =>
      match key.components[id]? with
      | none => []
      | some layout => lowerComponent id (2^(log2Ceil key.tupleWords)) data layout

def layoutAgrees (source : Component) (layout : Layout) : Bool :=
  match source with
  | .keccak => layout.keccak && layout.view == .bit && layout.booleanWords.isNone &&
      layout.sendSlots == 0 && layout.receiveSlots == 1
  | .r1cs data =>
    !layout.keccak && layout.sendSlots == data.sends.size && layout.receiveSlots == data.receives.size &&
    match layout.booleanWords with
    | some prefixWords => layout.view == .bit && prefixWords == data.bitWords &&
        (data.sends ++ data.receives).all (fun port => port.all fun word =>
          (projection word).bits.all fun (bit,_) => bit < 64*prefixWords)
    | none => match layout.view with
      | .bit => data.bitWords == data.witnessWords && data.native.isEmpty
      | .word => data.bitWords == 0 && data.boolean.isEmpty &&
        (data.sends ++ data.receives).all (fun port => port.all fun word =>
          match word with | .affine _ => false | _ => true)

def layoutsAgree (source : CheckedProgram) (key : Key) : Bool :=
  key.components.length == source.data.components.size &&
  (source.data.components.toList.zip key.components).all (fun (component,layout) => layoutAgrees component layout)

def sourceWidth (source : Component) (layout : Layout) : Nat :=
  match source with
  | .keccak => 4096+1600
  | .r1cs data => match layout.booleanWords with
    | some prefixWords => 64*prefixWords + (data.witnessWords-prefixWords)
    | none => data.witnessWords * if layout.view == .bit then 64 else 1

def shapeAgrees (source : CheckedProgram) (key : Key) : Prop :=
  key.entry = source.data.entry ∧ key.tupleWords = source.data.config.bus_words ∧
  key.programId = source.nativeId ∧ key.tensorBits = source.data.nativeVerifier.tensorDimension ∧
  key.maxInstanceBits = source.data.config.log_max_instances_per_component ∧ key.rmfe = true ∧
  key.inputBits = log2Ceil ((source.data.components.toList.zip key.components).foldl
    (fun width (component,layout) => max width (sourceWidth component layout)) 0) ∧
  key.outputBits = log2Ceil (source.data.components.toList.foldl (fun rows component =>
    match component with
    | .keccak => max rows (2^(log2Ceil key.tupleWords))
    | .r1cs data => max rows (max (max data.boolean.size data.native.size)
        (max data.sends.size data.receives.size * 2^(log2Ceil key.tupleWords)))) 0)

instance (source : CheckedProgram) (key : Key) : Decidable (shapeAgrees source key) := by
  unfold shapeAgrees
  infer_instance

/-- The exceptional component contributes its fixed receipt, not ordinary
R1CS gates; the twelve-round checks belong to the separate Keccak argument. -/
def fixedEntries (source : CheckedProgram) : List Entry :=
  source.data.components.toList.zipIdx.flatMap fun (component,id) =>
    match component with
    | .keccak => RCSModel.Standalone.keccakEntries id
    | .r1cs _ => []

/-- Exact agreement with independently decoded native sparse rows. Explicit
zeros are omitted and all remaining duplicates and their order are checked. -/
structure Certificate (source : CheckedProgram) (key : Key) : Type where
  layouts : layoutsAgree source key = true
  shape : shapeAgrees source key
  sparse : key.entries = entries source key
  fixed : (key.components.zipIdx.flatMap fun (component,id) =>
    if component.keccak then RCSModel.Standalone.keccakEntries id else []) = fixedEntries source

def certify (source : CheckedProgram) (key : Key) : Except String (Certificate source key) := do
  if layouts : layoutsAgree source key = true then
    if shape : shapeAgrees source key then
      if sparse : key.entries = entries source key then
        if fixed : (key.components.zipIdx.flatMap fun (component,id) =>
            if component.keccak then RCSModel.Standalone.keccakEntries id else []) = fixedEntries source then
          return ⟨layouts,shape,sparse,fixed⟩
        else throw "native key exceptional Keccak ports differ from the source"
      else throw "native key sparse rows differ from the source compiler"
    else throw "native key dimensions or recomputed program ID differ from the source"
  else throw "native key component layouts differ from the source"

/-- Per-entry agreement follows from the checked whole sparse description,
including absent/zero entries, without enumerating a dense matrix. -/
theorem Certificate.entry_eq {source key} (certificate : Certificate source key) (index : Nat) :
    key.entries[index]? = (entries source key)[index]? := by
  rw [certificate.sparse]

theorem Certificate.allEntries_eq {source key} (certificate : Certificate source key) :
    key.allEntries = entries source key ++ fixedEntries source := by
  unfold RCSModel.Standalone.Key.allEntries
  rw [certificate.sparse, certificate.fixed]

/-- Agreement is preserved by any affine row contraction. The coordinate
selection and coefficient weighting can in particular be those of the native
verifier's fixed matrix evaluation. -/
theorem Certificate.row_eval_eq {source key} (certificate : Certificate source key)
    (weight : Entry → F128) :
    (key.entries.map fun entry => entry.coefficient * weight entry).sum =
      ((entries source key).map fun entry => entry.coefficient * weight entry).sum := by
  rw [certificate.sparse]

/-- The native verifier's actual matrix MLE equals the independently compiled
source tensor, with the exceptional Keccak receipt included. -/
theorem Certificate.matrix_eq {source key} (certificate : Certificate source key)
    (point : List F128) :
    key.matrix point = LeanVM.Protocol.Verifier.sumE
      ((entries source key ++ fixedEntries source).map fun entry =>
        entry.coefficient * RCSModel.Accumulator.eqIndex (point.take 3) entry.channel *
        RCSModel.Accumulator.eqIndex ((point.drop 3).take key.outputBits) entry.row *
        RCSModel.Accumulator.eqIndex ((point.drop (3+key.outputBits)).take (1+key.inputBits)) entry.sourceIndex *
        RCSModel.Accumulator.eqIndex ((point.drop (3+key.outputBits)).drop (1+key.inputBits)) entry.component) := by
  unfold RCSModel.Standalone.Key.matrix
  rw [certificate.allEntries_eq]

/-- Exact native-key domain separator, matching Program::identity and the
standalone decoder; distinct from the concrete artifact's byte digest. -/
def nativeDigest (text : String) : LeanVM.Protocol.Digest256 :=
  LeanVM.Protocol.KeccakHash.keccak256
    ("Morglir/tiled-RCS/0.2/keccak-12-12/bit-tiling/pruned-whir/key".toUTF8.data.toList ++
      [0] ++ text.toUTF8.data.toList)

structure BoundNative (source : CheckedProgram) (text : String) where
  key : Key
  decoded : RCSModel.Standalone.decodeKey text = .ok key
  agreement : Certificate source key
  domain : key.programId = nativeDigest text

def loadNative (source : CheckedProgram) (text : String) : Except String (BoundNative source text) := do
  match decoded : RCSModel.Standalone.decodeKey text with
  | .error reason => throw reason
  | .ok key =>
    let agreement ← certify source key
    if domain : key.programId = nativeDigest text then
      return ⟨key,decoded,agreement,domain⟩
    else throw "native decoder program ID differs from exact native bytes"

/-- The source artifact's advertised native identity is now certified by a
separate native-key decode, exact sparse recompilation and byte-domain hash. -/
theorem BoundNative.source_domain {source text} (bound : BoundNative source text) :
    source.nativeId = nativeDigest text :=
  bound.agreement.shape.2.2.1.symm.trans bound.domain

end NativeAgreement
end RCSModel.Extraction.PermCS
