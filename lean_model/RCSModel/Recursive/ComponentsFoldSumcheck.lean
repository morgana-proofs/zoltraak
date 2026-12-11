module

public import RCSModel.Recursive.ComponentsFoldRoot
public import RCSModel.Recursive.FoldRequests

/-! All 43 ordinary round calls of an actual pinned root visit run one
standalone sumcheck over the public tensor point. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

def CertifiedFoldRoot.index {source} (root : CertifiedFoldRoot source) : Fin source.toConcrete.n_components :=
  ⟨22,(Array.getElem_of_getElem? root.root.identity).1⟩

theorem CertifiedFoldRoot.component {source} (root : CertifiedFoldRoot source) :
    source.toConcrete.toAbstract root.index = (root.root.component.toConcrete source.data.config.bus_words).toAbstract := by
  unfold Program.toAbstract
  rw [source.component_eq root.index root.root.component root.root.identity]

def CertifiedFoldRoot.tracePorts {source} (root : CertifiedFoldRoot source) (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (visit : Fin (trace.n_cmp_inst root.index)) : AbstractPermCS.Ports (Message source.data.config.bus_words)
      root.root.component.sends.size root.root.component.receives.size :=
  AbstractPermCS.Component.castPorts root.component (trace.ports root.index visit)

/-- Replay the gate receipts at a concrete component-22 visit. The starting
capacity and claim come from its terminal child cursor. The challenges are
the coordinates in OUTPUT and the returned value is the last call's result. -/
theorem fold_root_sumcheck {source} (root : CertifiedFoldRoot source) (round : CertifiedFoldRound source)
    (sponges : CertifiedSponges source) (callees : ChainCallees source) (width : 108 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace) (closed : statement.publicReceive=0)
    (visit : Fin (trace.n_cmp_inst root.index)) (old : KeccakState)
    (start : ∀ j : Fin 9, old[16+j.val] =
      (root.tracePorts trace visit).receive ⟨1,by have := root.receives; omega⟩ ⟨88+j.val,by omega⟩) :
    let p := root.tracePorts trace visit
    let cursor := p.receive ⟨1,by have := root.receives; omega⟩
    let output := p.receive ⟨0,by have := root.receives; omega⟩
    let initial := messageField cursor 101 (by omega)
    let point := List.ofFn fun i : Fin 43 ↦ messageField output (6+2*i.val) (by omega)
    let value := messageField (p.send (foldRootSlot root.sends (Fin.last 42))) 24 (by omega)
    ∃ coeffs : List (E × E), coeffs.length = 43 ∧
      (sumcheck initial 3 (List.replicate 43 none)).after (replayFold old initial coeffs).events =
        some (.ret (point,value)) := by
  let p := root.tracePorts trace visit
  have ok := AbstractPermCS.Component.castPorts_relation root.component _ (valid.1 root.index visit)
  obtain ⟨kind,cap,prior,links,point⟩ := fold_root_calls root.ports width p ok
  let call := fun i ↦ p.send (foldRootSlot root.sends i)
  have run (i : Fin 43) : FoldRequestStep (by omega) (call i) := by
    apply fold_call_executes round sponges callees (by omega) trace valid closed _ _ (kind i).1 (kind i).2
    exact ⟨root.index,visit,Fin.cast (congrArg AbstractPermCS.Component.n_send root.component).symm
      (foldRootSlot root.sends i),rfl⟩
  obtain ⟨cs,len,coords,final⟩ := replay_round_requests (by omega) 42 call run links old (fun j ↦ (start j).trans (cap j).symm)
  let cursor := p.receive ⟨1,by have := root.receives; omega⟩
  let output := p.receive ⟨0,by have := root.receives; omega⟩
  have eqPrior : messageField (call 0) 11 (by omega) = messageField cursor 101 (by omega) :=
    messageField_eq_of_limbs _ _ prior
  have eqCoord (i : Fin 43) : messageField (call i) 13 (by omega) = messageField output (6+2*i.val) (by omega) :=
    messageField_eq_of_limbs _ _ (point i)
  change (replayFold old (messageField (call 0) 11 _) cs).point = _ at coords
  rw [eqPrior] at coords final
  simp_rw [eqCoord] at coords
  have replay := replay_fold_sumcheck old (messageField cursor 101 (by omega)) cs VerifierProgram.ret
  dsimp only at replay
  rw [VerifierProgram.bind_ret,len,coords,final] at replay
  exact ⟨cs,len,replay⟩

end RCSModel.Recursive.Components
