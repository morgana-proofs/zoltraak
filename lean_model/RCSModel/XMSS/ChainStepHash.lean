module

public import RCSModel.XMSS.ShortChain
public import RCSModel.XMSS.ChainViews

/-! The chain step, short sponge and exceptional permutation as one Winternitz
transition. Each equality connects actual port words of satisfying components. -/
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS

/-- Low word first on the bus. -/
def messageDigestAt (m : Message bus) (i : Nat) (h : i+1 < bus) : HashSig.Digest :=
  (m ⟨i+1,h⟩).toBitVec ++ (m ⟨i,by omega⟩).toBitVec

def wireContext (key : LeanXmss.LeafIndex) (chain : LeanXmss.ChainIndex) (pos : Nat) : BitVec 64 :=
  chainContext (BitVec.ofNat 32 key.val) (BitVec.ofNat 6 chain.val) (BitVec.ofNat 2 pos)

set_option maxHeartbeats 800000 in
private theorem hashArgs (pos : Fin 3) (width : 13 ≤ bus)
    (p : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((chainStep pos).toConcrete bus).toAbstract.relation p) :
    (fun j : Fin 9 ↦ p.send 0 ⟨2+j.val,by omega⟩) =
      chainShortArgs (p.receive 0 ⟨2,by omega⟩) (p.receive 0 ⟨3,by omega⟩)
        (UInt64.ofBitVec (chainHeader (p.receive 0 ⟨4,by omega⟩).toBitVec))
        (p.receive 0 ⟨5,by omega⟩) (p.receive 0 ⟨6,by omega⟩) := by
  funext j
  fin_cases j <;> simp [chainShortArgs,List.getD]
  · exact sent_received_same (chainStep pos) p valid (0 : Fin 2) (0 : Fin 1) ⟨2,by omega⟩ ⟨2,by omega⟩ (by simp [chainStep,Array.getD])
  · exact sent_received_same (chainStep pos) p valid (0 : Fin 2) (0 : Fin 1) ⟨3,by omega⟩ ⟨3,by omega⟩ (by simp [chainStep,Array.getD])
  · exact congrArg UInt64.ofBitVec (chainStep_context pos (by omega) p valid).1
  · exact sent_received_same (chainStep pos) p valid (0 : Fin 2) (0 : Fin 1) ⟨5,by omega⟩ ⟨5,by omega⟩ (by simp [chainStep,Array.getD])
  · exact sent_received_same (chainStep pos) p valid (0 : Fin 2) (0 : Fin 1) ⟨6,by omega⟩ ⟨6,by omega⟩ (by simp [chainStep,Array.getD])
  · exact sent_constant (chainStep pos) p valid (0 : Fin 2) ⟨7,by omega⟩ 0 (by simp [chainStep,Array.getD])
  · exact sent_constant (chainStep pos) p valid (0 : Fin 2) ⟨8,by omega⟩ 0 (by simp [chainStep,Array.getD])
  · exact sent_constant (chainStep pos) p valid (0 : Fin 2) ⟨9,by omega⟩ 1 (by simp [chainStep,Array.getD])
  · exact sent_constant (chainStep pos) p valid (0 : Fin 2) ⟨10,by omega⟩ 0 (by simp [chainStep,Array.getD])

structure ChainStepTransition (width : 52 ≤ bus) (pos : Fin 3) (key : LeanXmss.LeafIndex)
    (chain : LeanXmss.ChainIndex) (input next : Message bus) : Prop where
  nextTag : next ⟨0,by omega⟩ = 0
  nextId : next ⟨1,by omega⟩ = (5+pos.val).toUInt64
  nextContext : (next ⟨4,by omega⟩).toBitVec = wireContext key chain (pos.val+1)
  parameter : messageDigestAt next 2 (by omega) = messageDigestAt input 2 (by omega)
  nextDigest : messageDigestAt next 5 (by omega) =
    LeanXmss.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600
      (messageDigestAt input 2 (by omega)) (.chain key pos)
      (LeanXmss.Verification.chainPayload chain (messageDigestAt input 5 (by omega)))
  endpoint : messageDigestAt next 7 (by omega) = messageDigestAt input 7 (by omega)

/-- The successor gets the actual scheme hash, under the same public parameter,
and the original receipt is bound to the endpoint promised by that successor. -/
theorem chainStep_transition (width : 52 ≤ bus) (pos : Fin 3) (key : LeanXmss.LeafIndex)
    (chain : LeanXmss.ChainIndex) (p : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((chainStep pos).toConcrete bus).toAbstract.relation p)
    (ctx : (p.receive 0 ⟨4,by omega⟩).toBitVec = wireContext key chain pos.val)
    (s : AbstractPermCS.Ports (Message bus) 1 1)
    (sponge : (spongeShort.toConcrete bus).toAbstract.relation s)
    (matchHash : s.receive 0 = p.send 0) (permutation : KeccakCall width (s.send 0)) :
    ChainStepTransition width pos key chain (p.receive 0) (p.send 1) := by
  have args := hashArgs pos (by omega) p valid
  rw [ctx] at args
  have hashed := spongeShort_chain width s sponge permutation _ _ _ _ key chain pos
    (by rw [matchHash]; exact args)
  rw [matchHash] at hashed
  have handoff := chainStep_hash_link pos (by omega) p valid
  have returned := chainStep_return_link pos (by omega) p valid
  have nextCtx := (chainStep_context pos (by omega) p valid).2
  rw [ctx] at nextCtx
  refine ⟨sent_constant (chainStep pos) p valid (1 : Fin 2) _ 0 (by simp [chainStep,Array.getD]),
    sent_constant (chainStep pos) p valid (1 : Fin 2) _ _ (by simp [chainStep,Array.getD]),
    nextCtx.trans (advanceChainContext_of_parts _ _ _ _), ?_, ?_, ?_⟩
  · have lo := sent_received_same (chainStep pos) p valid (1 : Fin 2) (0 : Fin 1)
      ⟨2,by omega⟩ ⟨2,by omega⟩ (by simp [chainStep,Array.getD])
    have hi := sent_received_same (chainStep pos) p valid (1 : Fin 2) (0 : Fin 1)
      ⟨3,by omega⟩ ⟨3,by omega⟩ (by simp [chainStep,Array.getD])
    exact congrArg₂ (fun (h l : UInt64) ↦ h.toBitVec ++ l.toBitVec) hi lo
  · rw [handoff.1,handoff.2] at hashed
    exact hashed
  · exact congrArg₂ (fun (h l : UInt64) ↦ h.toBitVec ++ l.toBitVec) returned.2 returned.1

end RCSModel.XMSS.Production
end
