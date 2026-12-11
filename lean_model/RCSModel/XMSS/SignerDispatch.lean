module

public import RCSModel.XMSS.Statement
public import RCSModel.XMSS.Certificates
public import RCSModel.Recursive.ComponentsEvents

/-! Reach a concrete verification dispatcher from each public signer row.
Starting at the public ROM boundary avoids any assumption that the call
multiset itself is a tree. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

theorem signer_dispatch {source : CheckedProgram} (certificate : CertifiedSubset source)
    (policy : SignerROM source) (width : 1 ≤ source.data.config.bus_words)
    (claims : List Claim) (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract (boundary source claims) trace)
    (m : Message source.data.config.bus_words) (publicRow : m ∈ signerRows source.data.config.bus_words claims) :
    ∃ (p : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 2),
      (verifyDispatcher.toConcrete source.data.config.bus_words).toAbstract.relation p ∧
      p.receive 1 = m ∧ ∀ slot, TraceSent trace (p.send slot) := by
  have included : m ∈ (boundary source claims).publicSend :=
    Multiset.mem_cons.mpr (.inr (Multiset.mem_coe.mpr publicRow))
  obtain ⟨id,visit,slot,matched⟩ := receive_of_public trace valid rfl m included
  obtain ⟨component,port⟩ : id.val=3 ∧ slot.val=1 := by
    have received := policy.receives.allowed width id (trace.ports id visit) (valid.1 id visit) slot
      ((congrFun matched _).trans (signerRows_tag width claims publicRow))
    simpa only [List.mem_singleton,Prod.mk.injEq] using received
  have same := abstract_component_eq source id verifyDispatcher (by simpa only [component] using certificate.dispatch.identity)
  let p := AbstractPermCS.Component.castPorts same (trace.ports id visit)
  refine ⟨p,AbstractPermCS.Component.castPorts_relation same _ (valid.1 id visit),?_,?_⟩
  · have preserved := AbstractPermCS.Component.castPorts_receive same (trace.ports id visit) slot
    have one : Fin.cast (congrArg AbstractPermCS.Component.n_receive same) slot = (1 : Fin 2) := Fin.ext port
    rw [one] at preserved
    exact preserved.trans matched
  · intro output
    exact ⟨id,visit,Fin.cast (congrArg AbstractPermCS.Component.n_send same).symm output,rfl⟩

end RCSModel.XMSS.Production
end
