module

public import RCSModel.XMSS.LoopRows

/-! Range certificates used to interpret actual loop words as bounded naturals. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

structure ZeroSlice (component : R1cs) (start count : Nat) : Type where
  offset : Nat
  valid : ∀ i : Fin count, component.boolean[offset+i.val]? = some (zeroRow (start+i.val))

def checkZeroSlice (component : R1cs) (offset start count : Nat) :
    Except String (ZeroSlice component start count) :=
  if valid : ∀ i : Fin count,
      component.boolean[offset+i.val]? = some (zeroRow (start+i.val)) then .ok ⟨offset,valid⟩
  else .error "source range-check rows changed"

theorem ZeroSlice.zero {component start count} (slice : ZeroSlice component start count)
    (frame : Frame (64*component.witnessWords))
    (holds : (component.toConcrete bus).boolean.Holds frame)
    (i : Fin count) (bound : start+i.val < 64*component.witnessWords) :
    frame ⟨start+i.val,bound⟩ = 0 := by
  obtain ⟨rowBound, shape⟩ := Array.getElem_of_getElem? (slice.valid i)
  exact zeroRow_sound component ⟨slice.offset+i.val,rowBound⟩ ⟨start+i.val,bound⟩ false shape frame holds

end RCSModel.XMSS.Production
