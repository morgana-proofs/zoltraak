module

public import RCSModel.XMSS.WotsSequence
public import RCSModel.XMSS.WotsChainEndpoints

/-! Collect the private signature values from the 64 active chain calls of one
concrete WOTS execution. All recovered endpoints use one signature-value
vector and one codeword. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

def blockFor (chain : LeanXmss.ChainIndex) : Fin 8 :=
  if chain.val < 7 then 0 else if chain.val < 15 then 1 else if chain.val < 24 then 2
  else if chain.val < 32 then 3 else if chain.val < 41 then 4 else if chain.val < 49 then 5
  else if chain.val < 58 then 6 else 7

theorem lane_lt : ∀ chain : LeanXmss.ChainIndex, chain.val-blockStart (blockFor chain)<9 := by decide

def laneFor (chain : LeanXmss.ChainIndex) : Fin 9 := ⟨chain.val-blockStart (blockFor chain),lane_lt chain⟩

theorem chain_slot : ∀ chain : LeanXmss.ChainIndex,
    (laneFor chain).val<blockCount (blockFor chain) ∧ blockChainIndex (blockFor chain) (laneFor chain)=chain := by decide

theorem slot_chain : ∀ (a : Fin 8) (lane : Fin 9), lane.val<blockCount a →
    blockFor (blockChainIndex a lane) = a ∧ laneFor (blockChainIndex a lane) = lane := by decide

variable {source : CheckedProgram} {cert : CertifiedSubset source}
  {trace : AbstractPermCS.Trace source.toConcrete.toAbstract} {fits : 52 ≤ source.data.config.bus_words}
  {entry first : Message source.data.config.bus_words} {key : LeanXmss.LeafIndex} {digest : HashSig.Digest}

def WotsSequence.signatureValues (s : WotsSequence cert trace fits entry first key digest)
    (chain : LeanXmss.ChainIndex) : HashSig.Digest :=
  messageDigestAt (wotsChain cert.lookups (s.visits (blockFor chain)).ports (laneFor chain)) 5 (by omega)

def WotsSequence.formatterEndpoints (s : WotsSequence cert trace fits entry first key digest)
    (chain : LeanXmss.ChainIndex) : HashSig.Digest :=
  messageDigestAt (wotsFormatter cert.lookups (s.visits (blockFor chain)).ports) (9+2*(laneFor chain).val) (by omega)

theorem WotsSequence.allEndpoints (s : WotsSequence cert trace fits entry first key digest)
    (callees : ChainCallees source) {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (boundary : statement.publicReceive=0) (chain : LeanXmss.ChainIndex) :
    s.formatterEndpoints chain = LeanXmss.Verification.recoverChain (m := Id) LeanVM.Semantics.keccakF1600
      (messageDigestAt entry 3 (by omega)) key chain (HashSig.digestDigits digest chain) (s.signatureValues chain) := by
  let v := s.visits (blockFor chain)
  have index : (wotsInput cert.lookups v.ports ⟨5,by omega⟩).toBitVec = (BitVec.ofNat 32 key.val).zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    have bound : key.val < 2^32 := key.isLt
    simp [BitVec.toNat_setWidth,v.cursor.index]
    rw [Nat.mod_eq_of_lt (show key.val < 4294967296 from bound),
      Nat.mod_eq_of_lt (show key.val < 18446744073709551616 by omega)]
  have result := v.rule.formatter_endpoint cert callees trace valid boundary fits v.sent key index digest v.cursor.shifted
    (laneFor chain) (chain_slot chain).1
  rw [(chain_slot chain).2,v.cursor.pp] at result
  exact result

end RCSModel.XMSS.Production
end
