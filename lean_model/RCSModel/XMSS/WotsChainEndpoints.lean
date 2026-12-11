module

public import RCSModel.XMSS.ChainWalk
public import RCSModel.XMSS.WotsBlockRule
public import RCSModel.XMSS.WotsDigits

/-! The endpoint sent to the leaf formatter by each active WOTS lane is the
pinned Winternitz recovery on that chain's signature value. -/
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

private theorem ordinal_bits (active : Fin 8) (lane : Fin 9) :
    (ordinalTable lane active).toBitVec =
      ((BitVec.ofNat 6 (blockChainIndex active lane).val).zeroExtend 64 <<< 33) := by
  revert active lane
  decide

private theorem digit_bits (digits : UInt64) (active : Fin 8) (lane : Fin 9) (live : lane.val<blockCount active) :
    digitPosition digits active lane = (BitVec.ofNat 2 (blockDigit digits lane).val).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [digitPosition,ite_eq_left live,BitVec.toNat_xor,
    show (0 : BitVec 64).toNat = 0 by rfl,Nat.xor_zero,slice_toNat _ _ 2 (by decide)]
  change _ = ((BitVec.ofNat 2 (blockDigit digits lane).val).zeroExtend 64).toNat
  have bound : (blockDigit digits lane).val < 4 := (blockDigit digits lane).isLt
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  change digits.toNat / 2^(2*lane.val)%4 = ((blockDigit digits lane).val%4)%2^64
  rw [Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt (by omega : (blockDigit digits lane).val<2^64)]
  rfl

private theorem digit_id (digit : HashSig.WinternitzDigit) :
    4 ^^^ (BitVec.ofNat 2 digit.val).zeroExtend 64 = (4+digit.val).toUInt64.toBitVec := by
  revert digit
  decide

theorem WotsBlockRule.formatter_endpoint {source : CheckedProgram} (certificate : CertifiedSubset source)
    (callees : ChainCallees source) (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (boundary : statement.publicReceive = 0) (fits : 52 ≤ source.data.config.bus_words)
    {p : WotsPorts certificate.lookups source.data.config.bus_words} {active : Fin 8} {digits : UInt64}
    (rule : WotsBlockRule certificate.lookups (by omega) p active digits)
    (sent : ∀ slot, TraceSent trace (p.send slot)) (key : LeanXmss.LeafIndex)
    (keyIn : (wotsInput certificate.lookups p ⟨5,by omega⟩).toBitVec = (BitVec.ofNat 32 key.val).zeroExtend 64)
    (digest : HashSig.Digest)
    (shift : messageDigestAt (wotsInput certificate.lookups p) 6 (by omega) = digest >>> (2*blockStart active))
    (lane : Fin 9) (live : lane.val < blockCount active) :
    messageDigestAt (wotsFormatter certificate.lookups p) (9+2*lane.val) (by omega) =
      LeanXmss.Verification.recoverChain (m := Id) LeanVM.Semantics.keccakF1600
        (messageDigestAt (wotsInput certificate.lookups p) 3 (by omega)) key (blockChainIndex active lane)
        (HashSig.digestDigits digest (blockChainIndex active lane))
        (messageDigestAt (wotsChain certificate.lookups p lane) 5 (by omega)) := by
  let l := certificate.lookups
  let call := wotsChain l p lane
  let digit := blockDigit digits lane
  have target := (rule.chainInputs lane).1
  rw [digit_bits digits active lane live,digit_id] at target
  have ctx := (rule.chainInputs lane).2
  rw [keyIn,ordinal_bits,digit_bits digits active lane live] at ctx
  have recovered := trace_recoverChain certificate callees trace valid boundary fits key (blockChainIndex active lane)
    digit call (sent _) (rule.callTags _) (UInt64.eq_of_toBitVec_eq target) ctx
  have pp : messageDigestAt call 2 (by omega) = messageDigestAt (wotsInput l p) 3 (by omega) :=
    congrArg₂ (fun (h l : UInt64) ↦ h.toBitVec ++ l.toBitVec) ((rule.parameters 1).1 lane) ((rule.parameters 0).1 lane)
  have endpoint : messageDigestAt (wotsFormatter l p) (9+2*lane.val) (by omega) = messageDigestAt call 7 (by omega) :=
    congrArg₂ (fun (h l : UInt64) ↦ h.toBitVec ++ l.toBitVec) (rule.endpoints lane 1) (rule.endpoints lane 0)
  have schemeDigit : digit = HashSig.digestDigits digest (blockChainIndex active lane) := by
    dsimp only [digit]
    rw [rule.maskedDigits]
    exact blockDigit_of_digest active lane live _ _ _ shift
  rw [pp,schemeDigit] at recovered
  exact endpoint.trans recovered

end RCSModel.XMSS.Production
end
