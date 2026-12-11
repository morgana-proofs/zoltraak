module

public import RCSModel.XMSS.LookupMasks

/-! Actual digit and pending-endpoint mask products in WOTS component9. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def blockCount (i : Fin 8) : Nat := #[7,8,9,8,9,8,9,6][i.val]
def digitMaskTable (i : Fin 8) : UInt64 := (2^(2*blockCount i)-1).toUInt64
def firstMaskTable (i : Fin 8) : UInt64 := if i.val=0 then 18446744073709551615 else 0
def plainMaskTable (i : Fin 8) : UInt64 :=
  if i.val=2 ∨ i.val=4 ∨ i.val=6 then 18446744073709551615 else 0

structure WotsMasks {program : CheckedProgram} (decoder : CertifiedWotsDecoder program) : Type where
  digits : LookupMaskSlice decoder.source.component
    ⟨4,by rw [decoder.words]; decide⟩ ⟨9,by rw [decoder.words]; decide⟩ digitMaskTable
  first : LookupMaskSlice decoder.source.component
    ⟨43,by rw [decoder.words]; decide⟩ ⟨50,by rw [decoder.words]; decide⟩ firstMaskTable
  plain : LookupMaskSlice decoder.source.component
    ⟨47,by rw [decoder.words]; decide⟩ ⟨51,by rw [decoder.words]; decide⟩ plainMaskTable

def checkWotsMasks {program : CheckedProgram} (decoder : CertifiedWotsDecoder program) :
    Except String (WotsMasks decoder) := do
  return ⟨← checkLookupMask decoder.source.component 82
      ⟨4,by rw [decoder.words]; decide⟩ ⟨9,by rw [decoder.words]; decide⟩ digitMaskTable,
    ← checkLookupMask decoder.source.component 851
      ⟨43,by rw [decoder.words]; decide⟩ ⟨50,by rw [decoder.words]; decide⟩ firstMaskTable true,
    ← checkLookupMask decoder.source.component 915
      ⟨47,by rw [decoder.words]; decide⟩ ⟨51,by rw [decoder.words]; decide⟩ plainMaskTable true⟩

/-- All three masks apply the correct lookup coefficient for one common token index. -/
theorem WotsMasks.sound {program : CheckedProgram} {decoder : CertifiedWotsDecoder program}
    (certificate : WotsMasks decoder) (frame : Frame (64*decoder.source.component.witnessWords))
    (holds : (decoder.source.component.toConcrete bus).boolean.Holds frame) :
    let active := decodedIndex (fun bit : Fin 3 => decide (frame ⟨bit.val,by rw [decoder.words]; omega⟩ ≠ 0))
    let word := fun i : Fin decoder.source.component.witnessWords => packedFrame (frameWord frame i)
    word ⟨9,by rw [decoder.words]; decide⟩ = word ⟨4,by rw [decoder.words]; decide⟩ &&& digitMaskTable active ∧
    word ⟨50,by rw [decoder.words]; decide⟩ = word ⟨43,by rw [decoder.words]; decide⟩ &&& firstMaskTable active ∧
    word ⟨51,by rw [decoder.words]; decide⟩ = word ⟨47,by rw [decoder.words]; decide⟩ &&& plainMaskTable active := by
  have selectors := decoder.selectors frame holds
  have fits : 520 ≤ 64*decoder.source.component.witnessWords := by rw [decoder.words]; decide
  exact ⟨certificate.digits.word frame fits holds _ selectors,
    certificate.first.word frame fits holds _ selectors,certificate.plain.word frame fits holds _ selectors⟩

end RCSModel.XMSS.Production
