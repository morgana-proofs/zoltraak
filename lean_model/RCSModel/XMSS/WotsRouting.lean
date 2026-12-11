module

public import RCSModel.XMSS.WotsLookups

/-! Semantic affine descriptions of all chain contexts and next-token routing. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def blockStart (index : Fin 8) : Nat := #[0,7,15,24,32,41,49,58][index.val]

def ordinalTable (ordinal : Fin 9) (index : Fin 8) : UInt64 :=
  ((((blockStart index+ordinal.val)%64)*2^33)).toUInt64

def chainPositionForm (ordinal : Fin 9) (bit : Fin 2) : BitForm :=
  xorForm ⟨true,#[576+2*ordinal.val+bit.val]⟩
    (lookupForm digitMaskTable ⟨2*ordinal.val+bit.val,by omega⟩)

def chainTargetForms (ordinal : Fin 9) : Array BitForm := Array.ofFn fun bit : Fin 3 =>
  if low : bit.val < 2 then chainPositionForm ordinal ⟨bit.val,low⟩ else ⟨true,#[]⟩

def wotsChainContextForms (ordinal : Fin 9) : Array BitForm := Array.ofFn fun bit : Fin 64 =>
  xorForm (xorForm ⟨false,#[192+bit.val]⟩ (lookupForm (ordinalTable ordinal) bit))
    (if low : 39 ≤ bit.val ∧ bit.val < 41 then chainPositionForm ordinal ⟨bit.val-39,by omega⟩ else {})

def nextBlockTable (index : Fin 8) : UInt64 := (index.val+1).toUInt64

def nextTokenForms : Array BitForm := Array.ofFn fun bit : Fin 64 =>
  if bit.val < 4 then lookupForm nextBlockTable bit else ⟨false,#[bit.val]⟩

def pendingForms : Array BitForm := Array.ofFn fun bit : Fin 64 => ⟨false,#[3200+bit.val,3264+bit.val]⟩

structure WotsRouting {program : CheckedProgram} (lookups : CertifiedWotsLookups program) : Type where
  chainTarget : ∀ ordinal : Fin 9, CheckedAffineWord
    (sendWord lookups.decoder.source.component ordinal.val 1) (chainTargetForms ordinal)
  chainContext : ∀ ordinal : Fin 9, CheckedAffineWord
    (sendWord lookups.decoder.source.component ordinal.val 4) (wotsChainContextForms ordinal)
  nextToken : CheckedAffineWord (sendWord lookups.decoder.source.component 10 2) nextTokenForms
  formatterToken : CheckedAffineWord (sendWord lookups.decoder.source.component 9 3) nextTokenForms
  pending : CheckedAffineWord (sendWord lookups.decoder.source.component 10 9) pendingForms

def checkWotsRouting {program : CheckedProgram} (lookups : CertifiedWotsLookups program) :
    Except String (WotsRouting lookups) := do
  let chains : ∀ ordinal : Fin 9, Except String
      (CheckedAffineWord (sendWord lookups.decoder.source.component ordinal.val 1) (chainTargetForms ordinal) ×
        CheckedAffineWord (sendWord lookups.decoder.source.component ordinal.val 4) (wotsChainContextForms ordinal)) :=
    fun ordinal => do
      return ⟨← checkAffineWord (sendWord lookups.decoder.source.component ordinal.val 1) (chainTargetForms ordinal),
        ← checkAffineWord (sendWord lookups.decoder.source.component ordinal.val 4) (wotsChainContextForms ordinal)⟩
  if good : ∀ ordinal : Fin 9, (chains ordinal).isOk then
    let all := fun ordinal => (chains ordinal).toOption.get (by
      have checked := good ordinal
      cases result : chains ordinal <;> simp_all [Except.isOk,Except.toBool,Except.toOption])
    return ⟨fun ordinal => (all ordinal).1, fun ordinal => (all ordinal).2,
      ← checkAffineWord (sendWord lookups.decoder.source.component 10 2) nextTokenForms,
      ← checkAffineWord (sendWord lookups.decoder.source.component 9 3) nextTokenForms,
      ← checkAffineWord (sendWord lookups.decoder.source.component 10 9) pendingForms⟩
  else throw "WOTS chain affine routing changed"

end RCSModel.XMSS.Production
