module

public import RCSModel.XMSS.AffineWordPorts
public import RCSModel.XMSS.LoopRows

/-! Actual Boolean swap-mask rows enforce ordinary conditional word selection. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def maskRow (flag left right output : Nat) (i : Fin 64) : Array BitForm :=
  #[⟨false,#[flag]⟩,⟨false,#[left+i.val,right+i.val]⟩,⟨false,#[output+i.val]⟩]

structure MaskSlice (component : R1cs) (flag left right output : Nat) : Type where
  offset : Nat
  valid : ∀ i : Fin 64, component.boolean[offset+i.val]? = some (maskRow flag left right output i)

def checkMaskSlice (component : R1cs) (offset flag left right output : Nat) :
    Except String (MaskSlice component flag left right output) :=
  if valid : ∀ i : Fin 64, component.boolean[offset+i.val]? = some (maskRow flag left right output i) then
    .ok ⟨offset,valid⟩ else .error "source swap-mask rows changed"

private theorem bitField_nonzero (value : ZMod 2) : bitField (decide (value ≠ 0)) = value := by
  have values : ∀ value : ZMod 2, value = 0 ∨ value = 1 := by decide
  rcases values value with h | h <;> simp [h,bitField]

/-- The committed mask word is exactly the input difference masked by the Boolean flag. -/
theorem MaskSlice.word {component : R1cs} (flag : Fin (64*component.witnessWords))
    (left right output : Fin component.witnessWords)
    (slice : MaskSlice component flag.val (64*left.val) (64*right.val) (64*output.val))
    (frame : Frame (64*component.witnessWords))
    (holds : (component.toConcrete bus).boolean.Holds frame) :
    packedFrame (frameWord frame output) =
      if decide (frame flag ≠ 0) then
        packedFrame (frameWord frame left) ^^^ packedFrame (frameWord frame right) else 0 := by
  apply UInt64.eq_of_toBitVec_eq
  simp only [apply_ite UInt64.toBitVec]
  change (packedFrame (frameWord frame output)).toBitVec =
    if decide (frame flag ≠ 0) then
      (packedFrame (frameWord frame left)).toBitVec ^^^ (packedFrame (frameWord frame right)).toBitVec else 0
  apply maskRows_value
  intro bit bound
  let i : Fin 64 := ⟨bit,bound⟩
  obtain ⟨rowBound,shape⟩ := Array.getElem_of_getElem? (slice.valid i)
  have equation := checked_row_equation component ⟨slice.offset+i.val,rowBound⟩
    ⟨false,#[flag.val]⟩ ⟨false,#[64*left.val+i.val,64*right.val+i.val]⟩
    ⟨false,#[64*output.val+i.val]⟩ shape frame holds
  have flagEval : evalBitForm ⟨false,#[flag.val]⟩ frame = frame flag := by
    simpa [evalBitForm,AffineMatrix.eval,Matrix.mulVec,dotProduct] using singleton_eval flag frame false
  have pairEval : evalBitForm ⟨false,#[64*left.val+i.val,64*right.val+i.val]⟩ frame =
      frame ⟨64*left.val+i.val,by omega⟩ + frame ⟨64*right.val+i.val,by omega⟩ := by
    simpa using evalBitForm_terms [⟨64*left.val+i.val,by omega⟩,⟨64*right.val+i.val,by omega⟩] frame false
  have outputEval : evalBitForm ⟨false,#[64*output.val+i.val]⟩ frame =
      frame ⟨64*output.val+i.val,by omega⟩ := by
    simpa [evalBitForm,AffineMatrix.eval,Matrix.mulVec,dotProduct] using
      singleton_eval ⟨64*output.val+i.val,by omega⟩ frame false
  rw [flagEval,pairEval,outputEval,← bitField_nonzero (frame flag),
    ← frameWord_bits frame left i,← frameWord_bits frame right i,← frameWord_bits frame output i,
    ← bitField_xor] at equation
  have bits := (bit_product_iff _ _ _).mp equation
  change (packedFrame (frameWord frame output)).toBitVec.getLsbD bit =
    (decide (frame flag ≠ 0) &&
      ((packedFrame (frameWord frame left)).toBitVec ^^^ (packedFrame (frameWord frame right)).toBitVec).getLsbD bit)
  rw [BitVec.getLsbD_xor]
  simpa only [BitVec.getLsb,BitVec.getLsbD,i] using bits.symm

end RCSModel.XMSS.Production
