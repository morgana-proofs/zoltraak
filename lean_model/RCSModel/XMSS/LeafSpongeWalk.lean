module

public import RCSModel.XMSS.LeafBlockVisit
public import RCSModel.XMSS.WotsAllEndpoints

/-! The eight full-sponge visits of one signer use a single state, starting
at zero and ending at the digest handed to the Merkle path. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

structure LeafSpongeWalk {source : CheckedProgram} (r : LeafExecution source) {entry first key digest}
    (seq : WotsSequence r.cert r.trace r.width entry first key digest) where
  block : ∀ a : Fin 8, LeafBlockVisit r (seq.visits a)
  initial : ∀ i : Fin 25, (block 0).sponge.ports.receive (1 : Fin 2) ⟨3+i.val,by have := r.width; omega⟩ = 0
  link : ∀ a : Fin 7, (block a.succ).sponge.ports.receive (1 : Fin 2) =
    (block a.castSucc).sponge.ports.send (1 : Fin 2)
  leaf : messageDigestAt entry 10 (by have := r.width; omega) =
    messageDigestAt ((block 7).sponge.ports.send (1 : Fin 2)) 3 (by have := r.width; omega)

theorem LeafExecution.spongeWalk {source : CheckedProgram} (r : LeafExecution source) (receipts : LeafReceipts source)
    (wotsRoutes : WotsCallees source) {entry first key digest} (seq : WotsSequence r.cert r.trace r.width entry first key digest) :
    Nonempty (LeafSpongeWalk r seq) := by
  have width := r.width
  let bs (a : Fin 8) := Classical.choice (r.reachedBlock receipts (seq.visits a))
  refine ⟨⟨bs,?_,?_,?_⟩⟩
  · let b := bs 0
    let p : Ports (Message source.data.config.bus_words) 2 1 := b.writer.ports
    have ok := b.writer.valid r.valid
    have same := r.sponge_state receipts b.sponge (p.send 0) (b.writer.sent (0 : Fin 2))
      (sent_constant (formatter 0) p ok (0 : Fin 2) _ 8386112019808603480 rfl)
      (sent_constant (formatter 0) p ok (0 : Fin 2) _ 18 rfl)
      ((sent_sent_same (formatter 0) p ok (0 : Fin 2) (1 : Fin 2) ⟨2,by omega⟩ ⟨3,by omega⟩ rfl).trans
        (congrFun b.rateMsg _).symm)
    intro i
    exact (congrFun same _).trans (formatter_initial_state (by omega) p ok i)
  · intro a
    let current := bs a.castSucc
    let after := bs a.succ
    apply r.sponge_state receipts after.sponge _ (current.sponge.sent (1 : Fin 2)) current.stateTag
    · exact current.stateTarget.trans (by change (if a.val=7 then 10 else 18 : UInt64)=18; simp [show a.val≠7 by omega])
    · exact UInt64.toNat.inj (current.outputToken.trans after.inputToken.symm)
  · let last := seq.visits 7
    let b := bs 7
    let next := wotsNext r.cert.lookups last.ports
    obtain ⟨done,matched⟩ := reachedVisit r.valid rfl (by omega) 10 wotsRoutes.done wotsDone r.cert.wotsTerminal.identity
      (by decide) next (last.sent _) (last.rule.callTags _) (last.rule.targets.2.1.trans (by decide : successorTable 7=10))
    have token : (done.ports.receive (0 : Fin 2) ⟨2,by omega⟩).toNat = 32*(entry ⟨2,by omega⟩).toNat+7+1 := by
      have step := last.rule.nextToken
      rw [last.cursor.token] at step
      exact (congrArg UInt64.toNat (congrFun matched _)).trans step
    have delivered := r.terminal_state receipts done _ (b.sponge.sent (1 : Fin 2)) b.stateTag
      (b.stateTarget.trans (by decide : returnTable 7=10)) (UInt64.toNat.inj (b.outputToken.trans token.symm))
    have returned := wotsDone_returns_state (by omega) done.ports (done.valid r.valid)
    have finish : messageDigestAt next 10 (by omega) = messageDigestAt entry 10 (by omega) :=
      (congrArg₂ (fun (hi lo : UInt64) => hi.toBitVec ++ lo.toBitVec)
        last.rule.returnedLeaf.2 last.rule.returnedLeaf.1).trans last.cursor.leaf
    rw [← finish,← matched]
    exact congrArg₂ (fun (hi lo : UInt64) => hi.toBitVec ++ lo.toBitVec)
      (returned.2.trans (congrFun delivered _)) (returned.1.trans (congrFun delivered _))

end RCSModel.XMSS.Production
end
