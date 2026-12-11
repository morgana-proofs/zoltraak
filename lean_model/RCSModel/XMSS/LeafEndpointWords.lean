module

public import RCSModel.XMSS.LeafLayout

/-! Identify half-words crossing the boundary between adjacent rate blocks.
A split endpoint's pending high word comes from the preceding live chain. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

section
variable {source : CheckedProgram} {c : CertifiedSubset source}
  {trace : AbstractPermCS.Trace source.toConcrete.toAbstract} {fits : 52 ≤ source.data.config.bus_words}
  {entry first : Message source.data.config.bus_words} {key : LeanXmss.LeafIndex} {digest : HashSig.Digest}

def WotsSequence.endpointWord (s : WotsSequence c trace fits entry first key digest)
    (chain : LeanXmss.ChainIndex) (b : Fin 2) : UInt64 :=
  wotsFormatter c.lookups (s.visits (blockFor chain)).ports ⟨9+2*(laneFor chain).val+b.val,by omega⟩

theorem WotsSequence.endpoint_halves (s : WotsSequence c trace fits entry first key digest)
    (chain : LeanXmss.ChainIndex) :
    (s.endpointWord chain 1).toBitVec ++ (s.endpointWord chain 0).toBitVec = s.formatterEndpoints chain := by
  rfl

private theorem carry_geometry : ∀ i : Fin 7, i.succ.val%2=1 →
    blockFor (carryChain i.succ)=i.castSucc ∧
    laneFor (carryChain i.succ) = (if i.val=0 then 6 else 8 : Fin 9) := by decide

theorem WotsSequence.pending_high (s : WotsSequence c trace fits entry first key digest) (a : Fin 8) (odd : a.val%2=1) :
    wotsFormatter c.lookups (s.visits a).ports ⟨8,by omega⟩ = s.endpointWord (carryChain a) 1 := by
  revert odd
  refine Fin.cases (by intro h; exact False.elim ((by decide : ¬(0:Nat)%2=1) h)) (fun i h => ?_) a
  let before := s.visits i.castSucc
  let after := s.visits i.succ
  let lane := laneFor (carryChain i.succ)
  have geom := carry_geometry i h
  have pick : wotsNext c.lookups before.ports ⟨9,by omega⟩ = wotsChain c.lookups before.ports lane ⟨8,by omega⟩ := by
    rw [before.rule.pending]
    change _ = wotsChain c.lookups before.ports (laneFor (carryChain i.succ)) _
    rw [geom.2]
    by_cases zero : i.val=0
    · simp [zero]
    · have bound := i.isLt
      have active : i.val=2 ∨ i.val=4 ∨ i.val=6 := by change (i.val+1)%2=1 at h; omega
      simpa only [Fin.val_castSucc,zero,active,↓reduceIte]
  have transfer := after.rule.formatterState.2.2.trans ((congrFun (s.link i) _).trans pick)
  have high := before.rule.endpoints lane 1
  unfold WotsSequence.endpointWord
  rw [geom.1]
  exact transfer.trans high.symm

end

theorem same_packed_word {bus : Nat} (m n : Message bus) (off : Nat) (fits : off+2 ≤ bus)
    (same : messageDigestAt m off fits = messageDigestAt n off fits) (b : Fin 2) :
    m ⟨off+b.val,by omega⟩ = n ⟨off+b.val,by omega⟩ := by
  have lo (x : Message bus) : (messageDigestAt x off fits).extractLsb' 0 64 = (x ⟨off,by omega⟩).toBitVec :=
    BitVec.extractLsb'_append_eq_right (a := (x ⟨off+1,by omega⟩).toBitVec) (b := (x ⟨off,by omega⟩).toBitVec)
  have hi (x : Message bus) : (messageDigestAt x off fits).extractLsb' 64 64 = (x ⟨off+1,by omega⟩).toBitVec :=
    BitVec.extractLsb'_append_eq_left (a := (x ⟨off+1,by omega⟩).toBitVec) (b := (x ⟨off,by omega⟩).toBitVec)
  apply UInt64.eq_of_toBitVec_eq
  fin_cases b
  · exact (lo m).symm.trans ((congrArg (fun v : BitVec 128 => v.extractLsb' 0 64) same).trans (lo n))
  · exact (hi m).symm.trans ((congrArg (fun v : BitVec 128 => v.extractLsb' 64 64) same).trans (hi n))

end RCSModel.XMSS.Production
end
