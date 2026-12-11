module

public import RCSModel.XMSS.HonestBatch
public import RCSModel.XMSS.HonestEntryMessages

/-! The three complete messages of a controller visit, including the honest
choice of continuation and the zero padding out to the common bus width. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

theorem CertifiedBatchController.honest_messages {source : CheckedProgram} (c : CertifiedBatchController source)
    (width : 4 ≤ bus) (a n : Nat) (done : Bool) (addr : a+1<2^32) (count : n+1<2^32) :
    ∃ p : Ports (Message bus) 2 1, ((batchNext c.rows).toConcrete bus).toAbstract.relation p ∧
      p.receive 0=busMessage bus 0 1 [a.toUInt64,(n+1).toUInt64] ∧
      p.send 0=busMessage bus 0 3 [a.toUInt64] ∧
      p.send 1=busMessage bus 0 (if done then 2 else 1) [(a+1).toUInt64,n.toUInt64] := by
  obtain ⟨p,valid,inputA,inputN,selected⟩ := c.honest_visit width a n done addr count
  have rule := batchNext_sound c.count c.address width p valid
  have word (v : UInt64) (x : Nat) (eqn : v.toNat=x) : v=x.toUInt64 := by rw [← eqn]; rfl
  have readA := word _ _ inputA
  have readN := word _ _ inputN
  have newA := word _ (a+1) (rule.nextAddress.symm.trans (congrArg (·+1) inputA))
  have newN := word _ n (by have := rule.remaining; omega)
  refine ⟨p,valid,?_,?_,?_⟩
  · funext j
    by_cases within : j.val<4
    · obtain ⟨v,hv⟩ := j
      interval_cases v
      · exact rule.incomingTag
      · exact rule.incomingId
      · exact readA
      · exact readN
    · have zero := received_constant (batchNext c.rows) p valid (0 : Fin 1) j 0
        (by simp [batchNext,Array.getD,within])
      exact zero.trans (busMessage_padding _ _ _ j (by change 4≤j.val; omega)).symm
  · funext j
    by_cases within : j.val<3
    · obtain ⟨v,hv⟩ := j
      interval_cases v
      · exact rule.verifyTag
      · exact rule.verifyId
      · exact rule.verifyAddress.trans readA
    · have zero := sent_constant (batchNext c.rows) p valid (0 : Fin 2) j 0
        (by simp [batchNext,Array.getD,within])
      exact zero.trans (busMessage_padding _ _ _ j (by change 3≤j.val; omega)).symm
  · funext j
    by_cases within : j.val<4
    · obtain ⟨v,hv⟩ := j
      interval_cases v
      · exact rule.nextTag
      · exact selected
      · exact newA
      · exact newN
    · have zero := sent_constant (batchNext c.rows) p valid (1 : Fin 2) j 0
        (by simp [batchNext,Array.getD,within])
      exact zero.trans (busMessage_padding _ _ _ j (by change 4≤j.val; omega)).symm

end RCSModel.XMSS.Production
end
