module

public import RCSModel.XMSS.PathTransition

/-! Recover the full 32-sibling Merkle opening from the concrete path calls.
Every child used in the induction is supplied by the same balanced trace. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

theorem trace_authenticationPath {source : CheckedProgram} (cert : CertifiedSubset source)
    (callees : ChainCallees source) (routing : PathCallees source)
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (boundary : statement.publicReceive=0) (fits : 52 ≤ source.data.config.bus_words)
    (key : LeanXmss.LeafIndex) (m : Message source.data.config.bus_words) (sent : TraceSent trace m)
    (tag : m ⟨0,by omega⟩ = 0) (target : m ⟨1,by omega⟩ = 11) (ctx : PathContext (by omega) key 0 m) :
    ∃ path : Fin LeanXmss.logLifetime → HashSig.Digest, messageDigestAt m 7 (by omega) =
      LeanXmss.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600
        (messageDigestAt m 2 (by omega)) key path 32 (messageDigestAt m 5 (by omega)) := by
  let good := fun (l : Fin 33) ↦ ∀ msg : Message source.data.config.bus_words, TraceSent trace msg →
    msg ⟨0,by omega⟩=0 → msg ⟨1,by omega⟩=(if l.val=32 then 12 else 11) →
    PathContext (by omega) key l.val msg →
    ∃ siblings : List HashSig.Digest, siblings.length=32-l.val ∧ messageDigestAt msg 7 (by omega) =
      pathWalk (messageDigestAt msg 2 (by omega)) key l.val siblings (messageDigestAt msg 5 (by omega))
  have last : good (Fin.last 32) := by
    intro msg sent tag callee _
    have descriptor (i : Fin source.toConcrete.n_components) (id : i.val=12) :=
      abstract_component_eq source i pathDone (by simpa only [id] using cert.controls.path)
    obtain ⟨p,ok,receipt,_⟩ := called_of_send trace valid boundary (by omega) 12 _ (by change 0<1; decide)
      routing.done descriptor msg sent tag callee
    obtain ⟨lo,hi⟩ := pathDone_returns (by omega) p ok
    refine ⟨[],rfl,?_⟩
    rw [← receipt]
    exact congrArg₂ (fun (hi lo : UInt64) ↦ hi.toBitVec ++ lo.toBitVec) hi.symm lo.symm
  have next (l : Fin 32) (induct : good l.succ) : good l.castSucc := by
    intro msg sent tag callee ctx
    have before : l.castSucc.val ≠ 32 := by change l.val ≠ 32; omega
    rw [ite_eq_right before] at callee
    have descriptor (i : Fin source.toConcrete.n_components) (id : i.val=11) :=
      abstract_component_eq source i (pathStep cert.path.rows) (by simpa only [id] using cert.path.identity)
    obtain ⟨vis,ok,receipt,psent⟩ := called_of_send trace valid boundary (by omega) 11 _ (by change 0<1; decide)
      routing.step descriptor msg sent tag callee
    let p : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 1 := vis
    have same : p.receive 0=msg := receipt
    rw [← same] at ctx ⊢
    have step := pathStep_transition cert callees trace valid boundary fits p ok (psent (0 : Fin 2)) key l.val ctx
    obtain ⟨sibling,node⟩ := step.parent
    obtain ⟨siblings,len,recovered⟩ := induct (p.send 1) (psent (1 : Fin 2)) step.tag step.target step.context
    rw [step.root,step.parameter,node] at recovered
    refine ⟨sibling::siblings,?_,recovered⟩
    simp only [List.length_cons,Fin.val_succ,Fin.val_castSucc] at len ⊢
    omega
  have atLeaf : good 0 := Fin.reverseInduction (motive := good) last next 0
  obtain ⟨siblings,length,root⟩ := atLeaf m sent tag target ctx
  obtain ⟨path,scheme⟩ := pathWalk_pinned (messageDigestAt m 2 (by omega)) key siblings length (messageDigestAt m 5 (by omega))
  exact ⟨path,root.trans scheme⟩

end RCSModel.XMSS.Production
end
