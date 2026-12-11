module

public import RCSModel.XMSS.WotsMasks
public import RCSModel.XMSS.FrameBlocks

/-! The four gated128-bit digest shifts in actual WOTS component9. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def shiftAmount (branch : Fin 4) : Nat := 12+2*branch.val

def shiftActiveTable (branch : Fin 4) (index : Fin 8) : UInt64 :=
  if 2*blockCount index=shiftAmount branch then 1 else 0

def shiftDifference (branch : Fin 4) (bit : Fin 128) : BitForm :=
  ⟨false,(if bit.val+shiftAmount branch < 128 then #[256+bit.val+shiftAmount branch] else #[]) ++ #[3072+bit.val]⟩

def shiftGateRow (branch : Fin 4) (bit : Fin 128) : Array BitForm :=
  #[lookupForm (shiftActiveTable branch) (0 : Fin 64),shiftDifference branch bit,{}]

structure WotsShifts {program : CheckedProgram} (decoder : CertifiedWotsDecoder program) : Type where
  rows : ∀ branch : Fin 4, ∀ bit : Fin 128,
    decoder.source.component.boolean[339+128*branch.val+bit.val]? = some (shiftGateRow branch bit)

def checkWotsShifts {program : CheckedProgram} (decoder : CertifiedWotsDecoder program) :
    Except String (WotsShifts decoder) :=
  if rows : ∀ branch : Fin 4, ∀ bit : Fin 128,
      decoder.source.component.boolean[339+128*branch.val+bit.val]? = some (shiftGateRow branch bit) then
    .ok ⟨rows⟩ else .error "WOTS digest shift rows changed"

def selectedShift (index : Fin 8) : Fin 4 :=
  if index.val=7 then 0 else if index.val=0 then 1
  else if index.val=1 ∨ index.val=3 ∨ index.val=5 then 2 else 3

theorem selectedShift_amount (index : Fin 8) : shiftAmount (selectedShift index)=2*blockCount index := by
  revert index
  decide

/-- The surviving digest is shifted by exactly twice the number of active chain digits. -/
theorem WotsShifts.sound {program : CheckedProgram} {decoder : CertifiedWotsDecoder program}
    (certificate : WotsShifts decoder) (frame : Frame (64*decoder.source.component.witnessWords))
    (holds : (decoder.source.component.toConcrete bus).boolean.Holds frame) :
    let active := decodedIndex (fun bit : Fin 3 => decide (frame ⟨bit.val,by rw [decoder.words]; omega⟩ ≠ 0))
    blockBits frame 3072 128 (by rw [decoder.words]; decide) =
      blockBits frame 256 128 (by rw [decoder.words]; decide) >>> (2*blockCount active) := by
  let active := decodedIndex (fun bit : Fin 3 => decide (frame ⟨bit.val,by rw [decoder.words]; omega⟩ ≠ 0))
  let branch := selectedShift active
  have amount : shiftAmount branch=2*blockCount active := selectedShift_amount active
  have selectors := decoder.selectors frame holds
  have chosen : shiftActiveTable branch active=1 := by
    simp only [shiftActiveTable,amount,ite_true]
  have coefficient := lookupForm_evaluation frame (by rw [decoder.words]; decide) active selectors
    (shiftActiveTable branch) (0 : Fin 64)
  rw [chosen] at coefficient
  change evalBitForm (lookupForm (shiftActiveTable branch) (0 : Fin 64)) frame = 1 at coefficient
  change blockBits frame 3072 128 _ = blockBits frame 256 128 _ >>> (2*blockCount active)
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  rw [blockBits_bit frame 3072 128 _ bit bound,BitVec.getLsbD_ushiftRight]
  obtain ⟨rowBound,shape⟩ := Array.getElem_of_getElem? (certificate.rows branch ⟨bit,bound⟩)
  have row := checked_row_equation decoder.source.component ⟨339+128*branch.val+bit,rowBound⟩
    (lookupForm (shiftActiveTable branch) (0 : Fin 64)) (shiftDifference branch ⟨bit,bound⟩) {} shape frame holds
  rw [coefficient,one_mul,evalBitForm_zero] at row
  by_cases inside : bit+shiftAmount branch < 128
  · have form : shiftDifference branch ⟨bit,bound⟩ = ⟨false,#[256+bit+shiftAmount branch,3072+bit]⟩ := by
      simp only [shiftDifference,inside,↓reduceIte]
      rfl
    rw [form,evalBitForm_pair frame _ _ (by rw [decoder.words]; omega) (by rw [decoder.words]; omega) false] at row
    simp only [Bool.false_eq_true,↓reduceIte,add_zero] at row
    have equal : frame ⟨3072+bit,by rw [decoder.words]; omega⟩ =
        frame ⟨256+bit+shiftAmount branch,by rw [decoder.words]; omega⟩ := by
      have binary : ∀ a b : ZMod 2, a+b=0 → b=a := by decide
      exact binary _ _ row
    rw [equal,blockBits_bit frame 256 128 (by rw [decoder.words]; decide) _ (by omega)]
    have indexEqual : (⟨256+bit+shiftAmount branch,by rw [decoder.words]; omega⟩ :
        Fin (64*decoder.source.component.witnessWords)) =
        ⟨256+(2*blockCount active+bit),by rw [decoder.words]; omega⟩ := Fin.ext (by dsimp only; omega)
    exact congrArg (fun column => decide (frame column ≠ 0)) indexEqual
  · have form : shiftDifference branch ⟨bit,bound⟩ = ⟨false,#[3072+bit]⟩ := by
      simp only [shiftDifference,inside,↓reduceIte,Array.empty_append]
    rw [form,evalBitForm_single frame _ (by rw [decoder.words]; omega) false] at row
    simp only [Bool.false_eq_true,↓reduceIte,add_zero] at row
    rw [row,BitVec.getLsbD_of_ge _ _ (by omega)]
    decide

end RCSModel.XMSS.Production
