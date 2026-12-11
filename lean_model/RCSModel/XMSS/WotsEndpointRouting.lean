module

public import RCSModel.XMSS.WotsMessages

/-! Returned chain endpoints enter the leaf formatter without advice copies. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

theorem WotsDirectPorts.endpoints {program : CheckedProgram} {lookups : CertifiedWotsLookups program}
    (certificate : WotsDirectPorts lookups) (width : 27 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) lookups.decoder.source.component.sends.size
      lookups.decoder.source.component.receives.size)
    (valid : (lookups.decoder.source.component.toConcrete bus).toAbstract.relation ports)
    (ordinal : Fin 9) (bit : Fin 2) :
    ports.send ⟨9,by rw [lookups.sends]; decide⟩ ⟨9+2*ordinal.val+bit.val,by omega⟩ =
      ports.send ⟨ordinal.val,by rw [lookups.sends]; omega⟩ ⟨7+bit.val,by omega⟩ := by
  obtain ⟨frame,_,_,sent,_⟩ := frame_port_bindings lookups.decoder.source.component ports valid
  have formatter := frame_sent_physical ports frame sent
    ⟨9,by rw [lookups.sends]; decide⟩ ⟨9+2*ordinal.val+bit.val,by omega⟩
    ⟨30+2*ordinal.val+bit.val,by rw [lookups.decoder.words]; omega⟩ (by
      unfold sendWord
      rw [certificate.formatter]
      simp [formatterPortSkeleton,Array.getD,Array.getElem_ofFn,Nat.add_assoc]; omega)
  have chain := frame_sent_physical ports frame sent
    ⟨ordinal.val,by rw [lookups.sends]; omega⟩ ⟨7+bit.val,by omega⟩
    ⟨30+2*ordinal.val+bit.val,by rw [lookups.decoder.words]; omega⟩ (by
      unfold sendWord
      rw [certificate.chains ordinal]
      fin_cases bit <;> simp [chainPortSkeleton,Nat.add_assoc]; omega)
  exact formatter.trans chain.symm

end RCSModel.XMSS.Production
