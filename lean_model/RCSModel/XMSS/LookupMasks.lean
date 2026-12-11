module

public import RCSModel.XMSS.LookupWords
public import RCSModel.XMSS.WordPorts

/-! Word mask rows whose Boolean coefficients are selected from a fixed table. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def lookupMaskRow (left output : Nat) (table : Fin 8 → UInt64) (bit : Fin 64) (swapped : Bool := false) : Array BitForm :=
  if swapped then #[lookupForm table bit,⟨false,#[64*left+bit.val]⟩,⟨false,#[64*output+bit.val]⟩]
  else #[⟨false,#[64*left+bit.val]⟩,lookupForm table bit,⟨false,#[64*output+bit.val]⟩]

structure LookupMaskSlice (component : R1cs) (left output : Fin component.witnessWords)
    (table : Fin 8 → UInt64) : Type where
  offset : Nat
  swapped : Bool
  gates : ∀ bit : Fin 64, component.boolean[offset+bit.val]? = some (lookupMaskRow left.val output.val table bit swapped)

def checkLookupMask (component : R1cs) (offset : Nat) (left output : Fin component.witnessWords)
    (table : Fin 8 → UInt64) (swapped : Bool := false) : Except String (LookupMaskSlice component left output table) :=
  if gates : ∀ bit : Fin 64, component.boolean[offset+bit.val]? = some (lookupMaskRow left.val output.val table bit swapped) then
    .ok ⟨offset,swapped,gates⟩ else .error "lookup mask rows changed"

/-- Applying the certified one-hot lookup in each row gives the whole machine-word mask. -/
theorem LookupMaskSlice.word {component : R1cs} {left output : Fin component.witnessWords} {table}
    (certificate : LookupMaskSlice component left output table)
    (frame : Frame (64*component.witnessWords)) (fits : 520 ≤ 64*component.witnessWords)
    (holds : (component.toConcrete bus).boolean.Holds frame) (active : Fin 8)
    (selectors : ∀ index : Fin 8, frame ⟨512+index.val,by omega⟩ = if index=active then 1 else 0) :
    packedFrame (frameWord frame output) = packedFrame (frameWord frame left) &&& table active := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro index bound
  let bit : Fin 64 := ⟨index,bound⟩
  obtain ⟨rowBound,shape⟩ := Array.getElem_of_getElem? (certificate.gates bit)
  have row : evalBitForm ⟨false,#[64*left.val+bit.val]⟩ frame *
      evalBitForm (lookupForm table bit) frame = evalBitForm ⟨false,#[64*output.val+bit.val]⟩ frame := by
    cases swap : certificate.swapped
    · have canonical : component.boolean[certificate.offset+bit.val] =
          #[⟨false,#[64*left.val+bit.val]⟩,lookupForm table bit,⟨false,#[64*output.val+bit.val]⟩] := by
        simpa only [swap,lookupMaskRow,Bool.false_eq_true,↓reduceIte] using shape
      exact checked_row_equation component ⟨certificate.offset+bit.val,rowBound⟩ _ _ _ canonical frame holds
    · have canonical : component.boolean[certificate.offset+bit.val] =
          #[lookupForm table bit,⟨false,#[64*left.val+bit.val]⟩,⟨false,#[64*output.val+bit.val]⟩] := by
        simpa only [swap,lookupMaskRow,↓reduceIte] using shape
      have reverse := checked_row_equation component ⟨certificate.offset+bit.val,rowBound⟩ _ _ _ canonical frame holds
      simpa only [mul_comm] using reverse

  rw [evalBitForm_single frame _ (by omega) false,
    lookupForm_evaluation frame fits active selectors,
    evalBitForm_single frame _ (by omega) false] at row
  simp only [Bool.false_eq_true,↓reduceIte,add_zero] at row
  rw [← frameWord_bits frame left bit,← frameWord_bits frame output bit] at row
  have equation := (bit_product_iff _ _ _).mp row
  rw [UInt64.toBitVec_and,BitVec.getLsbD_and]
  exact equation.symm

end RCSModel.XMSS.Production
