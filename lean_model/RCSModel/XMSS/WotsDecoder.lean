module

public import RCSModel.XMSS.Decoder
public import RCSModel.XMSS.BitFormOps
public import RCSModel.XMSS.LoopRows

/-! Proof-carrying certification of the production WOTS block's decoder rows. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def wotsDecoderRow (index : Fin 8) (bit : Fin 3) : Array BitForm :=
  #[⟨false,#[512+index.val]⟩,⟨index.val.testBit bit.val,#[bit.val]⟩,{}]

def wotsDecoderParity : BitForm := ⟨true,Array.ofFn fun i : Fin 8 => 512+i.val⟩

structure CertifiedWotsDecoder (program : CheckedProgram) : Type where
  source : SourceComponent program 9
  words : source.component.witnessWords = 55
  reserved : source.component.boolean[0]? = some (zeroRow 3)
  gates : ∀ index : Fin 8, ∀ bit : Fin 3,
    source.component.boolean[57+3*index.val+bit.val]? = some (wotsDecoderRow index bit)
  parity : source.component.boolean[81]? = some #[{},{},wotsDecoderParity]

def certifyWotsDecoder (program : CheckedProgram) : Except String (CertifiedWotsDecoder program) := do
  let source ← sourceComponent program 9
  if words : source.component.witnessWords = 55 then
    if reserved : source.component.boolean[0]? = some (zeroRow 3) then
      if gates : ∀ index : Fin 8, ∀ bit : Fin 3,
          source.component.boolean[57+3*index.val+bit.val]? = some (wotsDecoderRow index bit) then
        if parity : source.component.boolean[81]? = some #[{},{},wotsDecoderParity] then
          return ⟨source,words,reserved,gates,parity⟩
        else throw "WOTS decoder parity row changed"
      else throw "WOTS decoder bit-match rows changed"
    else throw "WOTS token reserved-bit row changed"
  else throw "WOTS decoder frame dimensions changed"

private theorem bitField_decide (value : ZMod 2) : bitField (decide (value ≠ 0)) = value := by
  revert value
  decide

/-- The source's decoded selectors equal a genuine one-hot vector for the input token bits. -/
theorem CertifiedWotsDecoder.selectors {program : CheckedProgram}
    (certificate : CertifiedWotsDecoder program)
    (frame : Frame (64*certificate.source.component.witnessWords))
    (holds : (certificate.source.component.toConcrete bus).boolean.Holds frame) :
    let input := fun bit : Fin 3 => decide (frame ⟨bit.val,by rw [certificate.words]; omega⟩ ≠ 0)
    ∀ index : Fin 8,
      frame ⟨512+index.val,by rw [certificate.words]; omega⟩ =
        if index = decodedIndex input then 1 else 0 := by
  let input := fun bit : Fin 3 => decide (frame ⟨bit.val,by rw [certificate.words]; omega⟩ ≠ 0)
  let selectors := fun index : Fin 8 => frame ⟨512+index.val,by rw [certificate.words]; omega⟩
  apply decoder_sound input selectors
  · intro index bit
    obtain ⟨bound,shape⟩ := Array.getElem_of_getElem? (certificate.gates index bit)
    have equation := checked_row_equation certificate.source.component ⟨57+3*index.val+bit.val,bound⟩
      ⟨false,#[512+index.val]⟩ ⟨index.val.testBit bit.val,#[bit.val]⟩ {} shape frame holds
    rw [evalBitForm_single frame _ (by rw [certificate.words]; omega) false,
      evalBitForm_single frame _ (by rw [certificate.words]; omega) (index.val.testBit bit.val),
      evalBitForm_zero] at equation
    simp only [Bool.false_eq_true,↓reduceIte,add_zero] at equation
    change selectors index * (frame ⟨bit.val,by rw [certificate.words]; omega⟩ +
      if index.val.testBit bit.val then 1 else 0) = 0 at equation
    change selectors index * (bitField (decide (frame ⟨bit.val,by rw [certificate.words]; omega⟩ ≠ 0)) +
      if index.val.testBit bit.val then 1 else 0) = 0
    rw [bitField_decide]
    exact equation
  · obtain ⟨bound,shape⟩ := Array.getElem_of_getElem? certificate.parity
    have equation := checked_row_equation certificate.source.component ⟨81,bound⟩ {} {} wotsDecoderParity shape frame holds
    rw [evalBitForm_zero,zero_mul] at equation
    let columns : Fin 8 → Fin (64*certificate.source.component.witnessWords) :=
      fun i => ⟨512+i.val,by rw [certificate.words]; omega⟩
    have affine := evalBitForm_terms (List.ofFn columns) frame true
    simp only [List.map_ofFn,List.toArray_ofFn,List.sum_ofFn] at affine
    change evalBitForm wotsDecoderParity frame = (∑ index,selectors index)+1 at affine
    rw [affine] at equation
    have binary : ∀ value : ZMod 2, value+1=0 → value=1 := by decide
    exact binary _ equation.symm

end RCSModel.XMSS.Production
