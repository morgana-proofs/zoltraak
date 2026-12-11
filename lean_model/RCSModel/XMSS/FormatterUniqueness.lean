module

public import RCSModel.XMSS.LeafTokenUniqueness

/-! The four formatter IDs share a single namespace of WOTS tokens. Two
different formatter kinds cannot consume the same token. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def isFormatter (key : UInt64) : Prop := key=13 ∨ key=14 ∨ key=15 ∨ key=16

instance : DecidablePred isFormatter :=
  fun k => inferInstanceAs (Decidable (k=13 ∨ k=14 ∨ k=15 ∨ k=16))

def formatAt (w : 3 ≤ bus) (u : Nat) (m : Message bus) : Prop :=
  m ⟨0,by omega⟩=0 ∧ isFormatter (m ⟨1,by omega⟩) ∧ (m ⟨2,by omega⟩).toNat=u

instance (w : 3 ≤ bus) (u : Nat) : DecidablePred (formatAt w u) :=
  fun m => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem LeafExecution.format_unique {source : CheckedProgram} (r : LeafExecution source) (u : Nat)
    (a b : ReceiveOccurrence r.trace) (ha : formatAt (by have := r.width; omega) u a.message)
    (hb : formatAt (by have := r.width; omega) u b.message) : a=b := by
  have width := r.width
  apply r.valid.receive_key_unique _ _ _ a b ha hb
  · apply Multiset.countP_eq_zero.mpr
    intro m member h
    have excluded (k : UInt64) (nz : k≠0) (actual : m ⟨1,by omega⟩=k) : False :=
      (Multiset.countP_eq_zero.mp (r.internal_call k nz ⟨2,by omega⟩ u) m member) ⟨h.1,actual,h.2.2⟩
    rcases h.2.1 with k | k | k | k <;> exact excluded _ (by decide) k
  · intro x y hx hy
    have previous (o : SendOccurrence r.trace) (h : formatAt (by omega) u o.message) :
        Nonempty (InputOf (r := r) o 9 9 u) := by
      have loc : (o.1.val,o.2.2.val) ∈ [(9,9)] := by
        rcases h.2.1 with k | k | k | k
        · exact leaf_call_origins r.cert r.origins (by omega) r.valid 3 o h.1 k
        · exact leaf_call_origins r.cert r.origins (by omega) r.valid 4 o h.1 k
        · exact leaf_call_origins r.cert r.origins (by omega) r.valid 5 o h.1 k
        · exact leaf_call_origins r.cert r.origins (by omega) r.valid 6 o h.1 k
      simp only [List.mem_singleton,Prod.mk.injEq] at loc
      let l := r.cert.lookups
      obtain ⟨p⟩ := actualLocalSend r.valid o l.decoder.source.component ⟨9,by rw [l.sends]; decide⟩
        (by simpa only [loc.1] using l.decoder.source.identity) loc.2
      let input : Fin l.decoder.source.component.receives.size := ⟨0,by rw [l.receipt]; decide⟩
      have same (j : Fin source.data.config.bus_words) := congrFun (p.message input) j
      obtain ⟨a,d,rule⟩ := wotsBlock_sound l r.cert.routing r.cert.direct (by omega) p.ports p.valid
      have tag := received_constant l.decoder.source.component p.ports p.valid input ⟨0,by omega⟩ 0
        (by simp [input,l.receipt,wotsBlockReceipt,Array.getD])
      have key := received_constant l.decoder.source.component p.ports p.valid input ⟨1,by omega⟩ 9
        (by simp [input,l.receipt,wotsBlockReceipt,Array.getD])
      refine ⟨⟨p.receipt input,p.visit input,loc.2,(same _).trans tag,(same _).trans key,?_⟩⟩
      exact (congrArg UInt64.toNat ((same _).trans (rule.formatterState.1.symm.trans (congrFun p.sent _)))).trans h.2.2
    obtain ⟨px⟩ := previous x hx
    obtain ⟨py⟩ := previous y hy
    exact px.same py (r.block_unique u _ _ px.received py.received)

end RCSModel.XMSS.Production
end
