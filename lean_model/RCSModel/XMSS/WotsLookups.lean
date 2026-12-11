module

public import RCSModel.XMSS.ChecksumSeries
public import RCSModel.XMSS.WotsShifts
public import RCSModel.XMSS.WotsMasks
public import RCSModel.XMSS.WordSlices
public import RCSModel.XMSS.LookupWords
public import RCSModel.XMSS.AffineCertificates

/-! Checked linear lookup targets of the deployed WOTS block. -/

set_option maxRecDepth 8192
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

def sendWord (component : R1cs) (slot word : Nat) : PortWord :=
  (component.sends.getD slot #[]).getD word (.constant 0)

def wotsBlockReceipt : Array PortWord :=
  #[.constant 0,.constant 9,.witness 0,.witness 1,.witness 2,.witness 3,.witness 4,.witness 5,
    bitRange 384 8,.witness 7,.witness 52,.witness 53]

def formatterTable (i : Fin 8) : UInt64 := #[13,14,15,14,15,14,15,16][i.val]
def successorTable (i : Fin 8) : UInt64 := if i.val=7 then 10 else 9
def returnTable (i : Fin 8) : UInt64 := if i.val=7 then 10 else 18

structure CertifiedWotsLookups (program : CheckedProgram) : Type where
  decoder : CertifiedWotsDecoder program
  masks : WotsMasks decoder
  shifts : WotsShifts decoder
  checksums : ChecksumSeries decoder.source.component
  sends : decoder.source.component.sends.size = 11
  receipt : decoder.source.component.receives = #[wotsBlockReceipt]
  formatter : CheckedAffineWord (sendWord decoder.source.component 9 1) (lookupWord formatterTable)
  successor : CheckedAffineWord (sendWord decoder.source.component 10 1) (lookupWord successorTable)
  returnTo : CheckedAffineWord (sendWord decoder.source.component 9 4) (lookupWord returnTable)

def certifyWotsLookups (program : CheckedProgram) : Except String (CertifiedWotsLookups program) := do
  let decoder ← certifyWotsDecoder program
  if sends : decoder.source.component.sends.size = 11 then
    if receipt : decoder.source.component.receives = #[wotsBlockReceipt] then
      return ⟨decoder,← checkWotsMasks decoder,← checkWotsShifts decoder,← checkChecksumSeries decoder.source.component,sends,receipt,
        ← checkAffineWord (sendWord decoder.source.component 9 1) (lookupWord formatterTable),
        ← checkAffineWord (sendWord decoder.source.component 10 1) (lookupWord successorTable),
        ← checkAffineWord (sendWord decoder.source.component 9 4) (lookupWord returnTable)⟩
    else throw "WOTS block receipt changed"
  else throw "WOTS block send count changed"

/-- A checked affine descriptor binds the actual emitted word, even with a different padded width. -/
theorem checkedAffine_sent {component : R1cs}
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (frame : Frame (64*component.witnessWords))
    (sent : ∀ slot word, evalWord ((component.sends[slot.val]).getD word.val (.constant 0)) frame.toField =
      word_to_F128 (ports.send slot word))
    (slot : Fin component.sends.size) (word : Fin bus) {expected}
    (certificate : CheckedAffineWord (sendWord component slot.val word.val) expected) :
    ports.send slot word = affineWord expected frame := by
  have equation := certificate.evaluation frame
  have descriptor : sendWord component slot.val word.val =
      (component.sends[slot.val]).getD word.val (.constant 0) := by
    simp [sendWord,Array.getD_eq_getD_getElem?,slot.isLt]
  rw [descriptor] at equation
  exact word_to_F128_injective ((sent slot word).symm.trans equation)

/-- The decoder's source bits are the low bits of the actual incoming token. -/
theorem CertifiedWotsLookups.frame_index {program : CheckedProgram}
    (certificate : CertifiedWotsLookups program) (width : 3 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) certificate.decoder.source.component.sends.size
      certificate.decoder.source.component.receives.size)
    (frame : Frame (64*certificate.decoder.source.component.witnessWords))
    (received : ∀ slot word, evalWord ((certificate.decoder.source.component.receives[slot.val]).getD word.val (.constant 0))
      frame.toField = word_to_F128 (ports.receive slot word)) :
    (ports.receive ⟨0,by rw [certificate.receipt]; decide⟩ ⟨2,by omega⟩).toNat % 8 =
      (decodedIndex (fun bit : Fin 3 => decide (frame ⟨bit.val,by rw [certificate.decoder.words]; omega⟩ ≠ 0))).val := by
  have projection := received ⟨0,by rw [certificate.receipt]; decide⟩ ⟨2,by omega⟩
  simp only [certificate.receipt,wotsBlockReceipt] at projection
  change evalWord (.witness 0) frame.toField = _ at projection
  have token := word_to_F128_injective
    ((witness_port_evaluation (words := certificate.decoder.source.component.witnessWords)
      frame ⟨0,by rw [certificate.decoder.words]; decide⟩).symm.trans projection)
  have index := decodedIndex_sliceWord frame (by rw [certificate.decoder.words]; decide)
  have slice := frameWord_slice frame ⟨0,by rw [certificate.decoder.words]; decide⟩ 3 (by decide)
  change (sliceWord frame 0 3).toNat = _ at slice
  rw [token] at slice
  exact (index.trans slice).symm

/-- Every lookup target is the selected table entry for the same actual input token. -/
theorem CertifiedWotsLookups.targets {program : CheckedProgram}
    (certificate : CertifiedWotsLookups program) (width : 5 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) certificate.decoder.source.component.sends.size
      certificate.decoder.source.component.receives.size)
    (valid : (certificate.decoder.source.component.toConcrete bus).toAbstract.relation ports) :
    ∃ active : Fin 8,
      (ports.receive ⟨0,by rw [certificate.receipt]; decide⟩ ⟨2,by omega⟩).toNat % 8 = active.val ∧
      ports.send ⟨9,by rw [certificate.sends]; decide⟩ ⟨1,by omega⟩ = formatterTable active ∧
      ports.send ⟨10,by rw [certificate.sends]; decide⟩ ⟨1,by omega⟩ = successorTable active ∧
      ports.send ⟨9,by rw [certificate.sends]; decide⟩ ⟨4,by omega⟩ = returnTable active := by
  obtain ⟨frame,holds,_,sent,received⟩ := frame_port_bindings certificate.decoder.source.component ports valid
  let input := fun bit : Fin 3 => decide (frame ⟨bit.val,by rw [certificate.decoder.words]; omega⟩ ≠ 0)
  let active := decodedIndex input
  have selectors := certificate.decoder.selectors frame holds
  change ∀ index : Fin 8, frame ⟨512+index.val,by rw [certificate.decoder.words]; omega⟩ =
    if index=active then 1 else 0 at selectors
  have selected (table : Fin 8 → UInt64) := lookupWord_evaluation frame
    (by rw [certificate.decoder.words]; decide) active selectors table
  refine ⟨active,?_,?_,?_,?_⟩
  · exact certificate.frame_index (by omega) ports frame received
  · have result := checkedAffine_sent ports frame sent
      ⟨9,by rw [certificate.sends]; decide⟩ ⟨1,by omega⟩ certificate.formatter
    rw [selected] at result
    exact result
  · have result := checkedAffine_sent ports frame sent
      ⟨10,by rw [certificate.sends]; decide⟩ ⟨1,by omega⟩ certificate.successor
    rw [selected] at result
    exact result
  · have result := checkedAffine_sent ports frame sent
      ⟨9,by rw [certificate.sends]; decide⟩ ⟨4,by omega⟩ certificate.returnTo
    rw [selected] at result
    exact result

end RCSModel.XMSS.Production
