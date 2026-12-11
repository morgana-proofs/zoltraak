module

public import RCSModel.XMSS.BatchEntry
public import RCSModel.XMSS.BooleanRows

/-! Checked row slices from larger loop components; unrelated rows remain unrestricted. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

structure SourceComponent (program : CheckedProgram) (id : Nat) : Type where
  component : R1cs
  identity : program.data.components[id]? = some (.r1cs component)

def sourceComponent (program : CheckedProgram) (id : Nat) : Except String (SourceComponent program id) :=
  match identity : program.data.components[id]? with
  | some (.r1cs component) => .ok ⟨component, identity⟩
  | _ => .error "expected an R1CS source component"

/-- An identified actual source row implies its F2 affine-product equation. -/
theorem checked_row_equation (component : R1cs) (row : Fin component.boolean.size)
    (a b c : BitForm) (shape : component.boolean[row] = #[a,b,c])
    (frame : Frame (64*component.witnessWords))
    (holds : (component.toConcrete bus).boolean.Holds frame) :
    evalBitForm a frame * evalBitForm b frame = evalBitForm c frame := by
  change component.boolean[row.val] = #[a,b,c] at shape
  have equation := congrFun holds row
  change evalBitForm ((component.boolean[row.val]).getD 0 {}) frame *
    evalBitForm ((component.boolean[row.val]).getD 1 {}) frame =
    evalBitForm ((component.boolean[row.val]).getD 2 {}) frame at equation
  simpa [shape] using equation

end RCSModel.XMSS.Production
