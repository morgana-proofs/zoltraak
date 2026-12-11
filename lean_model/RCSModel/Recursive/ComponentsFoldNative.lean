module

public import RCSModel.Recursive.ComponentsFoldVerifier
public import RCSModel.Recursive.FoldProofBytes

/-! A real fold-root visit supplies 43 pairs of coefficient words that the
standalone native verifier parses and consumes to the end of its sumcheck. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

theorem fold_root_native_sumcheck {source} (c : CertifiedFoldVerifier source)
    (sponges : CertifiedSponges source) (callees : ChainCallees source) (width : 140 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace) (closed : statement.publicReceive=0)
    (visit : Fin (trace.n_cmp_inst c.root.index)) (state : KeccakState)
    (cap : ∀ i : Fin 9, state[16+i.val] =
      (c.root.tracePorts trace visit).receive ⟨1,by have := c.root.receives; omega⟩ ⟨88+i.val,by omega⟩) :
    let p := c.root.tracePorts trace visit
    let cursor := p.receive ⟨1,by have := c.root.receives; omega⟩
    let out := p.receive ⟨0,by have := c.root.receives; omega⟩
    let claim := messageField cursor 101 (by omega)
    let point := List.ofFn fun i : Fin 43 ↦ messageField out (6+2*i.val) (by omega)
    let padding := ∏ i : Fin 21, (1+messageField out (50+2*i.val) (by omega))
    let target := messageField cursor 103 (by omega) * messageField out 92 (by omega) +
      messageField cursor 105 (by omega) * messageField out 138 (by omega) * padding
    ∃ (coefficients : List (E × E)) (final : VerifierProgramState),
      coefficients.length=43 ∧ final.proof=[] ∧
      LeanVM.Protocol.Compile.run (m := Id) keccakF1600 (sumcheck claim 3 (List.replicate 43 none))
        ⟨⟨state,[],none⟩,coefficientBytes coefficients,[],{}⟩ = some ((point,target),final) := by
  obtain ⟨_,cs,n,replayed⟩ := fold_root_verification c sponges callees width trace valid closed visit state cap
  obtain ⟨final,empty,ok⟩ := native_sumcheck_of_replay _ _ 43 cs n _ _ replayed
  exact ⟨cs,final,n,empty,ok⟩

end RCSModel.Recursive.Components
