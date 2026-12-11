module

public import RCSModel.XMSS.FormatterUniqueness

/-! Each full-sponge call receives its input token from the uniquely selected
formatter. This makes its ordinary input determine the visit that also reads
the state bus. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def formatOut (kind : Fin 4) : Fin (formatter kind).sends.size :=
  ⟨if kind.val=0 then 1 else 0,by fin_cases kind <;> decide⟩
def formatIn (kind : Fin 4) : Fin (formatter kind).receives.size := ⟨0,by simp [formatter]⟩

private theorem formatTokenWire : ∀ k : Fin 4,
    (formatter k).sends[formatOut k].getD 3 (.constant 0) = (formatter k).receives[formatIn k].getD 2 (.constant 0) := by decide
private theorem formatTagWire : ∀ k : Fin 4, (formatter k).receives[formatIn k].getD 0 (.constant 0) = .constant 0 := by decide
private theorem formatKeyWire : ∀ k : Fin 4, (formatter k).receives[formatIn k].getD 1 (.constant 0) = .constant (13+k.val) := by decide
private theorem formatKeys : ∀ k : Fin 4, isFormatter (13+k.val).toUInt64 := by decide

theorem LeafExecution.sponge_unique {source : CheckedProgram} (r : LeafExecution source) (u : Nat)
    (a b : ReceiveOccurrence r.trace) (ha : leafCallAt (by have := r.width; omega) 18 ⟨3,by have := r.width; omega⟩ u a.message)
    (hb : leafCallAt (by have := r.width; omega) 18 ⟨3,by have := r.width; omega⟩ u b.message) : a=b := by
  have width := r.width
  apply r.valid.receive_key_unique _ (r.internal_call 18 (by decide) _ u) _ a b ha hb
  intro x y hx hy
  have prev (o : SendOccurrence r.trace) (h : leafCallAt (by omega) 18 ⟨3,by omega⟩ u o.message) :
      ∃ p : ReceiveOccurrence r.trace, p.visit=o.visit ∧ o.2.2.val=(if o.1.val=13 then 1 else 0) ∧
        formatAt (by omega) u p.message := by
    have loc := leaf_call_origins r.cert r.origins (by omega) r.valid 7 o h.1 h.2.1
    change (o.1.val,o.2.2.val) ∈ [(13,1),(14,0),(15,0),(16,0)] at loc
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at loc
    have form : ∃ k : Fin 4, o.1.val=13+k.val ∧ o.2.2.val=(formatOut k).val := by
      rcases loc with f | f | f | f
      · exact ⟨0,f⟩
      · exact ⟨1,f⟩
      · exact ⟨2,f⟩
      · exact ⟨3,f⟩
    obtain ⟨k,id,slot⟩ := form
    obtain ⟨p⟩ := actualLocalSend r.valid o (formatter k) (formatOut k)
      (by simpa only [id] using r.cert.formatters.identity k) slot
    let input := formatIn k
    have msg (j : Fin source.data.config.bus_words) := congrFun (p.message input) j
    have tag := received_constant (formatter k) p.ports p.valid input ⟨0,by omega⟩ 0 (formatTagWire k)
    have key := received_constant (formatter k) p.ports p.valid input ⟨1,by omega⟩ (13+k.val) (formatKeyWire k)
    have linked := sent_received_same (formatter k) p.ports p.valid (formatOut k) input ⟨3,by omega⟩ ⟨2,by omega⟩ (formatTokenWire k)
    refine ⟨p.receipt input,p.visit input,?_,(msg _).trans tag,?_,?_⟩
    · rw [slot,id]
      simp [formatOut]
    · rw [msg,key]
      exact formatKeys k
    · exact (congrArg UInt64.toNat ((msg _).trans (linked.symm.trans (congrFun p.sent _)))).trans h.2.2
  obtain ⟨px,xv,xs,pxh⟩ := prev x hx
  obtain ⟨py,yv,ys,pyh⟩ := prev y hy
  have same := r.format_unique u px py pxh pyh
  have visits := xv.symm.trans ((congrArg ReceiveOccurrence.visit same).trans yv)
  rcases x with ⟨id,i,p⟩
  rcases y with ⟨id',j,q⟩
  change (⟨id,i⟩ : Sigma fun c => Fin (r.trace.n_cmp_inst c)) = ⟨id',j⟩ at visits
  cases visits
  have ports : p=q := Fin.ext (xs.trans ys.symm)
  cases ports
  rfl

end RCSModel.XMSS.Production
end
