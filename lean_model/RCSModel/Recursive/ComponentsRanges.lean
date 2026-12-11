module

public import RCSModel.Recursive.Components

/-! Checked finite identification of the deployed zero rows, followed by
universal consequences for arbitrary satisfying Boolean frames. -/

@[expose] public section
set_option maxRecDepth 2048
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

/-- (first gate row, first constrained bit) for the ten child arithmetic words. -/
def childHighBlocks : Array (Nat × Nat) :=
  #[(0,96),(32,800),(97,608),(129,544),(194,672),
    (226,32),(291,864),(356,736),(421,160),(453,928)]

abbrev singleHighRows : Prop := ∀ i : Fin 32,
  single.boolean.getD i.val #[] = zeroRow (96+i.val) ∧
  single.boolean.getD (32+i.val) #[] = zeroRow (544+i.val)

abbrev childHighRows : Prop := ∀ b : Fin 10, ∀ i : Fin 32,
  let (row, bit) := childHighBlocks.getD b.val (0,0)
  row+i.val < child.boolean.size ∧ bit+i.val < 64*child.witnessWords ∧
    child.boolean.getD (row+i.val) #[] = zeroRow (bit+i.val)

instance : Decidable singleHighRows := by unfold singleHighRows; infer_instance
instance : Decidable childHighRows := by unfold childHighRows; infer_instance

structure CertifiedHighRows : Type where
  single : singleHighRows
  child : childHighRows

def certifyHighRows : Except String CertifiedHighRows := do
  if s : singleHighRows then
    if c : childHighRows then return ⟨s,c⟩
    else throw "recursive child arithmetic zero rows changed"
  else throw "recursive singleton arithmetic zero rows changed"

/-- The finite zero-row check and full-descriptor check are both retained. -/
structure CertifiedComponents (program : CheckedProgram) : Type where
  descriptors : CertifiedPartition program
  ranges : CertifiedHighRows

def certifyComponents (program : CheckedProgram) : Except String (CertifiedComponents program) := do
  return ⟨← certifyPartition program, ← certifyHighRows⟩

theorem single_start_high (checked : CertifiedHighRows) (frame : Frame (64*9))
    (holds : (single.toConcrete bus).boolean.Holds frame) (i : Fin 32) :
    frame ⟨96+i.val, by omega⟩ = 0 := by
  apply zeroRow_sound single ⟨i.val, by change i.val < 97; omega⟩
    ⟨96+i.val, by change 96+i.val < 576; omega⟩ false _ frame holds
  exact (Array.getElem_eq_getD (xs := single.boolean) (i := i.val) #[]).trans (checked.single i).1

theorem single_next_high (checked : CertifiedHighRows) (frame : Frame (64*9))
    (holds : (single.toConcrete bus).boolean.Holds frame) (i : Fin 32) :
    frame ⟨544+i.val, by omega⟩ = 0 := by
  apply zeroRow_sound single ⟨32+i.val, by change 32+i.val < 97; omega⟩
    ⟨544+i.val, by change 544+i.val < 576; omega⟩ false _ frame holds
  exact (Array.getElem_eq_getD (xs := single.boolean) (i := 32+i.val) #[]).trans (checked.single i).2

theorem child_arithmetic_high (checked : CertifiedHighRows) (frame : Frame (64*15))
    (holds : (child.toConcrete bus).boolean.Holds frame) (block : Fin 10) (i : Fin 32) :
    frame ⟨(childHighBlocks.getD block.val (0,0)).2+i.val,
      (checked.child block i).2.1⟩ = 0 := by
  apply zeroRow_sound child ⟨_, (checked.child block i).1⟩ _ false _ frame holds
  exact (Array.getElem_eq_getD (xs := child.boolean)
    (i := (childHighBlocks.getD block.val (0,0)).1+i.val) #[]).trans (checked.child block i).2.2

end RCSModel.Recursive.Components
