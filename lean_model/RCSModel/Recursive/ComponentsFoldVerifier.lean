module

public import RCSModel.Recursive.ComponentsFoldSumcheck
public import RCSModel.Recursive.ComponentsFoldCoordinates

/-! The pinned fold root's local verifier: replay the single quadratic
sumcheck, check both claimed evaluation points, and tie its terminal value
to the two matrix evaluations and the weights in the child cursor. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

structure CertifiedFoldVerifier (source : CheckedProgram) where
  round : CertifiedFoldRound source
  root : CertifiedFoldRoot source
  terminal : FoldTerminalRows root.root.component
  scalars : FoldOutputPorts root.root.component root.sends root.receives
  coordinates : FoldCommonPoint root.root.component root.receives

def certifyFoldVerifier (source : CheckedProgram) : Except String (CertifiedFoldVerifier source) := do
  let round ← certifyFoldCalls source
  let root ← certifyFoldRoot source
  return ⟨round,root,(← certifyFoldTerminal root).down,(← certifyFoldOutput root).down,(← certifyFoldCommonPoint root).down⟩

theorem fold_root_verification {source} (c : CertifiedFoldVerifier source)
    (sponges : CertifiedSponges source) (callees : ChainCallees source) (width : 140 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace) (closed : statement.publicReceive=0)
    (visit : Fin (trace.n_cmp_inst c.root.index)) (old : KeccakState)
    (start : ∀ j : Fin 9, old[16+j.val] =
      (c.root.tracePorts trace visit).receive ⟨1,by have := c.root.receives; omega⟩ ⟨88+j.val,by omega⟩) :
    let p := c.root.tracePorts trace visit
    let cursor := p.receive ⟨1,by have := c.root.receives; omega⟩
    let out := p.receive ⟨0,by have := c.root.receives; omega⟩
    let initial := messageField cursor 101 (by omega)
    let point := List.ofFn fun i : Fin 43 ↦ messageField out (6+2*i.val) (by omega)
    let padded := ∏ i : Fin 21, (1+messageField out (50+2*i.val) (by omega))
    let terminal := messageField cursor 103 (by omega) * messageField out 92 (by omega) +
      messageField cursor 105 (by omega) * messageField out 138 (by omega) * padded
    (∀ i : Fin 22, messageField out (6+2*i.val) (by omega) = messageField out (94+2*i.val) (by omega)) ∧
      ∃ coeffs : List (E × E), coeffs.length = 43 ∧
        (sumcheck initial 3 (List.replicate 43 none)).after (replayFold old initial coeffs).events =
          some (.ret (point,terminal)) := by
  let p := c.root.tracePorts trace visit
  have ok := AbstractPermCS.Component.castPorts_relation c.root.component _ (valid.1 c.root.index visit)
  obtain ⟨cs,n,checked⟩ := fold_root_sumcheck c.root c.round sponges callees (by omega) trace valid closed visit old start
  have terminal := fold_terminal_ports c.terminal c.scalars width p ok
  dsimp only at terminal checked ⊢
  rw [terminal] at checked
  exact ⟨fold_common_point c.terminal c.coordinates width p ok,cs,n,checked⟩

end RCSModel.Recursive.Components
