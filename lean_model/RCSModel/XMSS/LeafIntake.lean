module

public import RCSModel.XMSS.LeafControlFlow
public import RCSModel.XMSS.SignerUniqueness

/-! Only one WOTS entry can consume the same row. The proof goes back to the
dispatcher receipt on the public read-once bus, counting both occurrences. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

structure LeafExecution (source : CheckedProgram) where
  cert : CertifiedSubset source
  rom : SignerROM source
  origins : LeafOrigins source
  width : 52 ≤ source.data.config.bus_words
  claims : List Claim
  bounded : claims.length ≤ 2^64
  trace : Trace source.toConcrete.toAbstract
  valid : Satisfies source.toConcrete.toAbstract (boundary source claims) trace

def leafCallAt (w : 2 ≤ bus) (callee : UInt64) (coordinate : Fin bus) (token : Nat) (m : Message bus) : Prop :=
  m ⟨0,by omega⟩ = 0 ∧ m ⟨1,by omega⟩ = callee ∧ (m coordinate).toNat = token

instance (w : 2 ≤ bus) (callee : UInt64) (coord : Fin bus) (token : Nat) :
    DecidablePred (leafCallAt w callee coord token) :=
  fun m => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem LeafExecution.internal_call {source : CheckedProgram} (run : LeafExecution source)
    (callee : UInt64) (nonzero : callee ≠ 0) (coord : Fin source.data.config.bus_words) (token : Nat) :
    (boundary source run.claims).publicSend.countP (leafCallAt (by have := run.width; omega) callee coord token) = 0 := by
  have width := run.width
  apply Multiset.countP_eq_zero.mpr
  intro m member call
  apply nonzero
  change m ∈ busMessage _ 0 source.data.entry.toUInt64 [run.claims.length.toUInt64] ::ₘ Multiset.ofList (signerRows _ _) at member
  rcases Multiset.mem_cons.mp member with entry | row
  · exact call.2.1.symm.trans ((congrFun entry ⟨1,by omega⟩).trans run.rom.entry)
  · have other := signerRows_tag (by omega) run.claims (Multiset.mem_coe.mp row)
    exact False.elim (by have := call.1.symm.trans other; contradiction)

theorem LeafExecution.entry_unique {source : CheckedProgram} (run : LeafExecution source) (row : Nat)
    (a b : ReceiveOccurrence run.trace)
    (ha : leafCallAt (by have := run.width; omega) 8 ⟨2,by have := run.width; omega⟩ row a.message)
    (hb : leafCallAt (by have := run.width; omega) 8 ⟨2,by have := run.width; omega⟩ row b.message) : a=b := by
  have width := run.width
  apply run.valid.receive_key_unique _ (run.internal_call 8 (by decide) _ row) _ a b ha hb
  intro x y hx hy
  have recover (o : SendOccurrence run.trace)
      (h : leafCallAt (by omega) 8 ⟨2,by omega⟩ row o.message) :
      ∃ visit : LocalSend o verifyDispatcher (0 : Fin 2), o.2.2.val=0 ∧
        (visit.receipt (1 : Fin 2)).message ⟨0,by omega⟩=2 ∧ ((visit.receipt (1 : Fin 2)).message ⟨1,by omega⟩).toNat=row := by
    have loc := leaf_call_origins run.cert run.origins (by omega) run.valid 0 o h.1 h.2.1
    change (o.1.val,o.2.2.val) ∈ [(3,0)] at loc
    simp only [List.mem_singleton,Prod.mk.injEq] at loc
    obtain ⟨p⟩ := actualLocalSend run.valid o verifyDispatcher (0 : Fin 2)
      (by simpa only [loc.1] using run.cert.dispatch.identity) loc.2
    have linked := sent_received_same verifyDispatcher p.ports p.valid (0 : Fin 2) (1 : Fin 2)
      ⟨2,by omega⟩ ⟨1,by omega⟩ rfl
    refine ⟨p,loc.2,?_,?_⟩
    · exact (congrFun (p.message (1 : Fin 2)) _).trans (verifyDispatcher_targets (by omega) p.ports p.valid).1
    · exact (congrArg UInt64.toNat ((congrFun (p.message (1 : Fin 2)) _).trans (linked.symm.trans (congrFun p.sent _)))).trans h.2.2
  obtain ⟨p,px,tagX,rowX⟩ := recover x hx
  obtain ⟨q,py,tagY,rowY⟩ := recover y hy
  have same := signer_address_unique run.rom (by omega) run.claims run.bounded run.trace run.valid _ _ tagX tagY
    (UInt64.toNat.inj (rowX.trans rowY.symm))
  exact sameSend_of_receipts p q (1 : Fin 2) (px.trans py.symm) same

end RCSModel.XMSS.Production
end
