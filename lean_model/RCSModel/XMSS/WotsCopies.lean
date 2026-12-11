module

public import RCSModel.XMSS.WotsDirectPorts
public import RCSModel.XMSS.WordPortBindings

/-! Unchanged public parameters and formatter-state arguments in the WOTS loop. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

theorem WotsDirectPorts.parameter_links {program : CheckedProgram} {lookups : CertifiedWotsLookups program}
    (certificate : WotsDirectPorts lookups) (width : 7 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) lookups.decoder.source.component.sends.size
      lookups.decoder.source.component.receives.size)
    (valid : (lookups.decoder.source.component.toConcrete bus).toAbstract.relation ports) (bit : Fin 2) :
    (∀ ordinal : Fin 9, ports.send ⟨ordinal.val,by rw [lookups.sends]; omega⟩ ⟨2+bit.val,by omega⟩ =
      ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨3+bit.val,by omega⟩) ∧
    ports.send ⟨9,by rw [lookups.sends]; decide⟩ ⟨5+bit.val,by omega⟩ =
      ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨3+bit.val,by omega⟩ ∧
    ports.send ⟨10,by rw [lookups.sends]; decide⟩ ⟨3+bit.val,by omega⟩ =
      ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨3+bit.val,by omega⟩ := by
  obtain ⟨frame,_,_,sent,received⟩ := frame_port_bindings lookups.decoder.source.component ports valid
  have input := frame_received_physical ports frame received
    ⟨0,by rw [lookups.receipt]; decide⟩ ⟨3+bit.val,by omega⟩
    ⟨1+bit.val,by rw [lookups.decoder.words]; omega⟩ (by fin_cases bit <;> simp [lookups.receipt,wotsBlockReceipt])
  constructor
  · intro ordinal
    have chain := frame_sent_physical ports frame sent
      ⟨ordinal.val,by rw [lookups.sends]; omega⟩ ⟨2+bit.val,by omega⟩
      ⟨1+bit.val,by rw [lookups.decoder.words]; omega⟩ (by
        unfold sendWord; rw [certificate.chains ordinal]; fin_cases bit <;> rfl)
    exact chain.trans input.symm
  · constructor
    · have formatter := frame_sent_physical ports frame sent
        ⟨9,by rw [lookups.sends]; decide⟩ ⟨5+bit.val,by omega⟩
        ⟨1+bit.val,by rw [lookups.decoder.words]; omega⟩ (by
          unfold sendWord; rw [certificate.formatter]; fin_cases bit <;> simp [formatterPortSkeleton,Array.getD ])
      exact formatter.trans input.symm
    · have successor := frame_sent_physical ports frame sent
        ⟨10,by rw [lookups.sends]; decide⟩ ⟨3+bit.val,by omega⟩
        ⟨1+bit.val,by rw [lookups.decoder.words]; omega⟩ (by
          unfold sendWord; rw [certificate.successor]; fin_cases bit <;> rfl)
      exact successor.trans input.symm

/-- Old token, address context and pending word enter the formatter unchanged. -/
theorem WotsDirectPorts.formatter_state_args {program : CheckedProgram} {lookups : CertifiedWotsLookups program}
    (certificate : WotsDirectPorts lookups) (width : 10 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) lookups.decoder.source.component.sends.size
      lookups.decoder.source.component.receives.size)
    (valid : (lookups.decoder.source.component.toConcrete bus).toAbstract.relation ports) :
    ports.send ⟨9,by rw [lookups.sends]; decide⟩ ⟨2,by omega⟩ =
      ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨2,by omega⟩ ∧
    ports.send ⟨9,by rw [lookups.sends]; decide⟩ ⟨7,by omega⟩ =
      ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨5,by omega⟩ ∧
    ports.send ⟨9,by rw [lookups.sends]; decide⟩ ⟨8,by omega⟩ =
      ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨9,by omega⟩ := by
  obtain ⟨frame,_,_,sent,received⟩ := frame_port_bindings lookups.decoder.source.component ports valid
  have link (sendIndex receiveIndex : Fin bus) (source : Fin lookups.decoder.source.component.witnessWords)
      (sendShape : sendWord lookups.decoder.source.component 9 sendIndex.val = .witness source.val)
      (receiveShape : (lookups.decoder.source.component.receives[0]'(by rw [lookups.receipt]; decide)).getD
        receiveIndex.val (.constant 0) = .witness source.val) :
      ports.send ⟨9,by rw [lookups.sends]; decide⟩ sendIndex =
        ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ receiveIndex :=
    (frame_sent_physical ports frame sent _ sendIndex source sendShape).trans
      (frame_received_physical ports frame received _ receiveIndex source receiveShape).symm
  refine ⟨?_,?_,?_⟩
  · exact link ⟨2,by omega⟩ ⟨2,by omega⟩ ⟨0,by rw [lookups.decoder.words]; decide⟩
      (by unfold sendWord; rw [certificate.formatter]; simp [formatterPortSkeleton,Array.getD ]) (by simp [lookups.receipt,wotsBlockReceipt])
  · exact link ⟨7,by omega⟩ ⟨5,by omega⟩ ⟨3,by rw [lookups.decoder.words]; decide⟩
      (by unfold sendWord; rw [certificate.formatter]; simp [formatterPortSkeleton,Array.getD ]) (by simp [lookups.receipt,wotsBlockReceipt])
  · exact link ⟨8,by omega⟩ ⟨9,by omega⟩ ⟨7,by rw [lookups.decoder.words]; decide⟩
      (by unfold sendWord; rw [certificate.formatter]; simp [formatterPortSkeleton,Array.getD ]) (by simp [lookups.receipt,wotsBlockReceipt])

theorem WotsDirectPorts.successor_context {program : CheckedProgram} {lookups : CertifiedWotsLookups program}
    (certificate : WotsDirectPorts lookups) (width : 6 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) lookups.decoder.source.component.sends.size
      lookups.decoder.source.component.receives.size)
    (valid : (lookups.decoder.source.component.toConcrete bus).toAbstract.relation ports) :
    ports.send ⟨10,by rw [lookups.sends]; decide⟩ ⟨5,by omega⟩ =
      ports.receive ⟨0,by rw [lookups.receipt]; decide⟩ ⟨5,by omega⟩ := by
  obtain ⟨frame,_,_,sent,received⟩ := frame_port_bindings lookups.decoder.source.component ports valid
  have input := frame_received_physical ports frame received
    ⟨0,by rw [lookups.receipt]; decide⟩ ⟨5,by omega⟩ ⟨3,by rw [lookups.decoder.words]; decide⟩
    (by simp [lookups.receipt,wotsBlockReceipt])
  have successor := frame_sent_physical ports frame sent
    ⟨10,by rw [lookups.sends]; decide⟩ ⟨5,by omega⟩ ⟨3,by rw [lookups.decoder.words]; decide⟩
    (by unfold sendWord; rw [certificate.successor]; rfl)
  exact successor.trans input.symm

/-- All eleven WOTS outputs are ordinary calls, separately from the state bus. -/
theorem WotsDirectPorts.call_tags {program : CheckedProgram} {lookups : CertifiedWotsLookups program}
    (certificate : WotsDirectPorts lookups) (width : 1 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) lookups.decoder.source.component.sends.size
      lookups.decoder.source.component.receives.size)
    (valid : (lookups.decoder.source.component.toConcrete bus).toAbstract.relation ports)
    (slot : Fin lookups.decoder.source.component.sends.size) : ports.send slot ⟨0,by omega⟩ = 0 := by
  apply sent_constant lookups.decoder.source.component ports valid slot _ 0
  simp only [Array.getElem_eq_getD #[]]
  have bound : slot.val < 11 := by rw [← lookups.sends]; exact slot.isLt
  by_cases chain : slot.val < 9
  · rw [certificate.chains ⟨slot.val,chain⟩]
    rfl
  · have tail : slot.val=9 ∨ slot.val=10 := by omega
    rcases tail with formatter | successor
    · rw [formatter,certificate.formatter]
      simp [formatterPortSkeleton,Array.getD]
    · rw [successor,certificate.successor]
      rfl

end RCSModel.XMSS.Production
