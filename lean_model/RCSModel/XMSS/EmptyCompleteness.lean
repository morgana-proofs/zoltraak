module

public import RCSModel.AbstractPermCS.SingleVisit
public import RCSModel.XMSS.HonestDoneMessage
public import RCSModel.XMSS.ProgramCertificate

/-! An empty public XMSS batch uses exactly the entry and done components.
This constructs their frames and joins their actual send/receive messages. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.Extraction.PermCS

theorem empty_complete {source : CheckedProgram} (cert : SoundnessCertificate source) :
    AcceptsWithin source.toConcrete.toAbstract 1 (boundary source []) := by
  have width := cert.width
  have count : source.toConcrete.n_components.val=20 := cert.rom.count
  let entry : Fin source.toConcrete.n_components := ⟨0,by omega⟩
  let doneId : Fin source.toConcrete.n_components := ⟨2,by omega⟩
  obtain ⟨p,pvalid,pin,pout⟩ := honest_entry_messages (by omega : 4 ≤ source.data.config.bus_words) 0 (by decide) true
  obtain ⟨q,qvalid,qin⟩ := honest_done_message (by omega : 4 ≤ source.data.config.bus_words) 0
  have hp := abstract_component_eq source entry batchEntry cert.components.entry.identity
  have hq := abstract_component_eq source doneId batchDone cert.components.controls.batch
  obtain ⟨t,ct,vt⟩ := satisfies_one_visit entry hp p pvalid
  obtain ⟨u,cu,vu⟩ := satisfies_one_visit doneId hq q qvalid
  have left : Satisfies source.toConcrete.toAbstract
      ⟨{busMessage _ 0 0 [0]},{busMessage _ 0 2 [0,0]}⟩ t := by
    change Satisfies _ ⟨∑ s : Fin 1, {p.receive s},∑ s : Fin 1, {p.send s}⟩ t at vt
    simpa only [Fin.sum_univ_one,pin,pout,↓reduceIte] using vt
  have right : Satisfies source.toConcrete.toAbstract ⟨{busMessage _ 0 2 [0,0]},0⟩ u := by
    change Satisfies _ ⟨∑ s : Fin 1, {q.receive s},∑ s : Fin 0, {q.send s}⟩ u at vu
    simpa only [Fin.sum_univ_one,qin,Finset.univ_eq_empty,Finset.sum_empty] using vu
  refine ⟨t.append u,?_,?_⟩
  · intro j
    change t.n_cmp_inst j+u.n_cmp_inst j ≤ 1
    rw [ct,cu]
    have different : entry≠doneId := by intro eqn; have := congrArg Fin.val eqn; contradiction
    split <;> split <;> simp_all
  · simpa only [boundary,cert.rom.entry,signerRows,List.zipIdx_nil,List.map_nil,List.length_nil,
      Multiset.coe_singleton,show (0 : Nat).toUInt64=0 by decide] using left.compose right

end RCSModel.XMSS.Production
end
