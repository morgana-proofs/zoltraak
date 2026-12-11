module

public import RCSModel.XMSS.ChainWalk
public import RCSModel.XMSS.PathRule
public import RCSModel.XMSS.ShortNode

/-! Semantics of the Merkle hash on a reached path step. Port balance recovers
the short-sponge visit and its exceptional Keccak child in the same trace. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

theorem pathStep_hash {source : CheckedProgram} (certificate : CertifiedSubset source)
    (callees : ChainCallees source) (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (boundary : statement.publicReceive=0) (fits : 52 ≤ source.data.config.bus_words)
    (p : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 1)
    (path : ((pathStep certificate.path.rows).toConcrete source.data.config.bus_words).toAbstract.relation p)
    (sent : TraceSent trace (p.send 0)) (singleLayer : (p.receive 0 ⟨4,by omega⟩).toBitVec[32]=false) :
    ∃ (sibling : HashSig.Digest) (level : UInt64),
      1 ≤ level.toNat ∧ level.toNat ≤ 32 ∧
      (p.send 1 ⟨4,by omega⟩).toBitVec = advancePathContext (p.receive 0 ⟨4,by omega⟩).toBitVec level.toBitVec ∧
      messageDigestAt (p.send 1) 5 (by omega) = LeanXmss.Verification.tweakableHash (m := Id)
        LeanVM.Semantics.keccakF1600 (messageDigestAt (p.receive 0) 2 (by omega))
        (.node level.toNat (((p.receive 0 ⟨4,by omega⟩).toBitVec.extractLsb' 1 31).toNat))
        (let value := messageDigestAt (p.receive 0) 5 (by omega)
         if (p.receive 0 ⟨4,by omega⟩).toNat.testBit 0 then HashSig.OverPermutation.nodePayload sibling value
         else HashSig.OverPermutation.nodePayload value sibling) := by
  let cmp := pathStep certificate.path.rows
  have rule := pathStep_sound certificate.path (by omega) p path
  obtain ⟨level,positive,bound,ctx,hdr⟩ := rule.header
  obtain ⟨lo,hi,left0,left1,right0,right1⟩ := rule.children
  let index := (p.receive 0 ⟨4,by omega⟩).toBitVec.extractLsb' 1 31
  let bits := level.toBitVec.extractLsb' 0 6
  have idxHeader : p.send 0 ⟨4,by omega⟩ = nodeHeader index bits :=
    UInt64.eq_of_toBitVec_eq (hdr.trans (pathHeader_as_node _ _ singleLayer))
  have descriptor (i : Fin source.toConcrete.n_components) (id : i.val=17) :=
    abstract_component_eq source i spongeShort (by simpa only [id] using certificate.sponges.short)
  obtain ⟨s,sponge,receipt,ssent⟩ := called_of_send trace valid boundary (by omega) 17 _ (by change 0<1; decide)
    callees.short descriptor (p.send 0) sent (sent_constant cmp p path (0 : Fin 2) ⟨0,by omega⟩ 0 (by simp [cmp,pathStep,Array.getD])) rule.hashTarget
  have target := spongeShort_target (by omega) s sponge
  have keccak := keccakCall_of_send certificate.sponges callees trace valid boundary fits _ (ssent (0 : Fin 1)) target.1 target.2
  let short : AbstractPermCS.Ports (Message source.data.config.bus_words) 1 1 := s
  have shortReceipt : short.receive 0 = p.send 0 := receipt
  have args : (fun j : Fin 9 ↦ short.receive 0 ⟨2+j.val,by omega⟩) =
      nodeShortArgs (p.receive 0 ⟨2,by omega⟩) (p.receive 0 ⟨3,by omega⟩) (nodeHeader index bits)
        (p.send 0 ⟨5,by omega⟩) (p.send 0 ⟨6,by omega⟩) (p.send 0 ⟨7,by omega⟩) (p.send 0 ⟨8,by omega⟩) := by
    rw [shortReceipt]
    funext j
    fin_cases j
    · exact sent_received_same cmp p path (0 : Fin 2) (0 : Fin 1) ⟨2,by omega⟩ ⟨2,by omega⟩ (by simp [cmp,pathStep,Array.getD])
    · exact sent_received_same cmp p path (0 : Fin 2) (0 : Fin 1) ⟨3,by omega⟩ ⟨3,by omega⟩ (by simp [cmp,pathStep,Array.getD])
    · exact idxHeader
    · rfl
    · rfl
    · rfl
    · rfl
    · exact sent_constant cmp p path (0 : Fin 2) ⟨9,by omega⟩ 1 (by simp [cmp,pathStep,Array.getD])
    · exact sent_constant cmp p path (0 : Fin 2) ⟨10,by omega⟩ 0 (by simp [cmp,pathStep,Array.getD])
  have node := spongeShort_node fits short sponge keccak _ _ _ _ _ _ index bits args
  have levelVal : bits.toNat=level.toNat := by
    simp [bits,BitVec.extractLsb'_toNat,Nat.mod_eq_of_lt (by omega : level.toNat<64)]
  rw [shortReceipt,rule.hashResult.1,rule.hashResult.2,levelVal,left0,left1,right0,right1] at node
  refine ⟨hi.toBitVec ++ lo.toBitVec,level,positive,bound,ctx,?_⟩
  split <;> rename_i swap <;> simp [messageDigestAt,index,swap,HashSig.Digest,HashSig.digestBits] at node ⊢ <;> exact node

end RCSModel.XMSS.Production
end
