module

public import RCSModel.Extraction.PermCS

/-!
Certificates for the terminal components of the deployed XMSS program. A runtime
check compares the entire descriptor, including all rows and ports, with the
actual decoded export. The semantic lemmas quantify over arbitrary satisfying
frames and do not use the witness generator.
-/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def zeroRow (column : Nat) (value : Bool := false) : Array BitForm :=
  #[{}, {}, ⟨value, #[column]⟩]

def bitRange (start count : Nat) : PortWord :=
  .affine (Array.ofFn fun i : Fin count => (⟨false, #[start+i.val]⟩ : BitForm))

def batchDone : R1cs where
  witnessWords := 2
  bitWords := 2
  boolean := Array.ofFn fun i : Fin 64 => zeroRow (64+i.val)
  native := #[]
  sends := #[]
  receives := #[#[.constant 0, .constant 2, .witness 0, .affine #[]]]

def chainDone : R1cs where
  witnessWords := 5
  bitWords := 5
  boolean := (Array.ofFn fun i : Fin 23 => zeroRow (169+i.val)) ++
    #[zeroRow 167 true, zeroRow 168 true]
  native := #[]
  sends := #[]
  receives := #[#[.constant 0, .constant 7, .witness 0, .witness 1,
    bitRange 128 41, .witness 3, .witness 4, .witness 3, .witness 4]]

def pathDone : R1cs where
  witnessWords := 5
  bitWords := 5
  boolean := (Array.ofFn fun i : Fin 25 => zeroRow (167+i.val)) ++
    (Array.ofFn fun i : Fin 5 => zeroRow (161+i.val)) ++ #[zeroRow 166 true]
  native := #[]
  sends := #[]
  receives := #[#[.constant 0, .constant 12, .witness 0, .witness 1,
    bitRange 128 39, .witness 3, .witness 4, .witness 3, .witness 4]]

/-- These equalities identify the proved descriptors with the actual decoded artifact. -/
structure CertifiedControls (program : CheckedProgram) : Type where
  batch : program.data.components[2]? = some (.r1cs batchDone)
  chain : program.data.components[7]? = some (.r1cs chainDone)
  path : program.data.components[12]? = some (.r1cs pathDone)

/-- Produces kernel-visible descriptor identities; failure is explicit. -/
def certifyControls (program : CheckedProgram) : Except String (CertifiedControls program) := do
  if batch : program.data.components[2]? = some (.r1cs batchDone) then
    if chain : program.data.components[7]? = some (.r1cs chainDone) then
      if path : program.data.components[12]? = some (.r1cs pathDone) then
        return ⟨batch, chain, path⟩
      else throw "XMSS path_done descriptor changed"
    else throw "XMSS chain_3 descriptor changed"
  else throw "XMSS batch_done descriptor changed"

/-- A singleton sparse row evaluates the addressed bit plus its affine constant. -/
theorem singleton_eval {wires : Nat} (column : Fin wires)
    (frame : Fin wires → ZMod 2) (value : Bool) :
    ({ linear := fun (_ : Unit) i =>
          (BitForm.linear ⟨value, #[column.val]⟩ i.val),
       constant := fun _ => BitForm.affineConstant ⟨value, #[column.val]⟩ } :
      AffineMatrix Unit (Fin wires) (ZMod 2)).eval frame () =
        frame column + (if value then 1 else 0) := by
  simp [AffineMatrix.eval, Matrix.mulVec, dotProduct, BitForm.linear,
    BitForm.affineConstant, List.count_cons, List.count_nil, ← Fin.ext_iff]

/-- Soundness of an arbitrary actual zero-product row, including affine ones. -/
theorem zeroRow_sound (component : R1cs) (row : Fin component.boolean.size)
    (column : Fin (64*component.witnessWords)) (value : Bool)
    (shape : component.boolean[row] = zeroRow column.val value)
    (frame : Fin (64*component.witnessWords) → ZMod 2)
    (holds : (component.toConcrete bus).boolean.Holds frame) :
    frame column = if value then 1 else 0 := by
  change component.boolean[row.val] = zeroRow column.val value at shape
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  have equation := congrFun holds row
  change (component.booleanMatrix 0).eval frame row *
    (component.booleanMatrix 1).eval frame row =
    (component.booleanMatrix 2).eval frame row at equation
  have left : (component.booleanMatrix 0).eval frame row = 0 := by
    simp [R1cs.booleanMatrix, shape, zeroRow, AffineMatrix.eval,
      Matrix.mulVec, dotProduct, BitForm.linear, BitForm.affineConstant]
  have right : (component.booleanMatrix 1).eval frame row = 0 := by
    simp [R1cs.booleanMatrix, shape, zeroRow, AffineMatrix.eval,
      Matrix.mulVec, dotProduct, BitForm.linear, BitForm.affineConstant]
  have target : (component.booleanMatrix 2).eval frame row =
      frame column + (if value then 1 else 0) := by
    simpa [R1cs.booleanMatrix, shape, zeroRow, AffineMatrix.eval,
      Matrix.mulVec, dotProduct] using singleton_eval column frame value
  rw [left, right, zero_mul, target] at equation
  cases value
  · simpa using equation.symm
  · have shifted := congrArg (fun x : ZMod 2 => x+1) equation
    simpa [add_assoc, two] using shifted.symm

/-- The production batch terminal accepts only zero remaining count bits. -/
theorem batchDone_count_zero (frame : Fin 128 → ZMod 2)
    (holds : (batchDone.toConcrete bus).boolean.Holds frame) (i : Fin 64) :
    frame ⟨64+i.val, by omega⟩ = 0 := by
  exact zeroRow_sound batchDone i ⟨64+i.val, by change 64+i.val < 128; omega⟩ false
    (by change batchDone.boolean[i.val] = _; simp [batchDone]) frame holds

/-- The production chain terminal is exactly position three, not an unconstrained return. -/
theorem chainDone_position (frame : Fin 320 → ZMod 2)
    (holds : (chainDone.toConcrete bus).boolean.Holds frame) :
    frame ⟨167, by decide⟩ = 1 ∧ frame ⟨168, by decide⟩ = 1 := by
  constructor
  · exact zeroRow_sound chainDone ⟨23, by decide⟩ ⟨167, by decide⟩ true rfl frame holds
  · exact zeroRow_sound chainDone ⟨24, by decide⟩ ⟨168, by decide⟩ true rfl frame holds

theorem chainDone_context_bound (frame : Fin 320 → ZMod 2)
    (holds : (chainDone.toConcrete bus).boolean.Holds frame) (i : Fin 23) :
    frame ⟨169+i.val, by omega⟩ = 0 := by
  apply zeroRow_sound chainDone ⟨i.val, by simp [chainDone]; omega⟩
    ⟨169+i.val, by change 169+i.val < 320; omega⟩ false _ frame holds
  simp [chainDone, Array.getElem_append_left, i.isLt]

/-- The terminal path's six level bits encode 32. -/
theorem pathDone_level_high (frame : Fin 320 → ZMod 2)
    (holds : (pathDone.toConcrete bus).boolean.Holds frame) :
    frame ⟨166, by decide⟩ = 1 :=
  zeroRow_sound pathDone ⟨30, by decide⟩ ⟨166, by decide⟩ true rfl frame holds

theorem pathDone_level_low (frame : Fin 320 → ZMod 2)
    (holds : (pathDone.toConcrete bus).boolean.Holds frame) (i : Fin 5) :
    frame ⟨161+i.val, by omega⟩ = 0 := by
  apply zeroRow_sound pathDone ⟨25+i.val, by simp [pathDone]; omega⟩
    ⟨161+i.val, by change 161+i.val < 320; omega⟩ false _ frame holds
  simp [pathDone, Array.getElem_push, i.isLt]

end RCSModel.XMSS.Production
