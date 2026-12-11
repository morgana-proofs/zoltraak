module

public import RCSModel.XMSS.HonestEntry
public import RCSModel.XMSS.Statement

/-! Encode an honest entry's complete padded boundary. This permits attaching
the first batch-controller visit without any assumptions about unused ports. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

theorem busMessage_padding {bus : Nat} (tag code : UInt64) (payload : List UInt64) (j : Fin bus)
    (past : 2+payload.length ≤ j.val) : busMessage bus tag code payload j = 0 := by
  unfold busMessage
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by simpa only [List.length_append,List.length_cons,List.length_nil] using past :
    ([tag,code]++payload).length ≤ j.val)]
  rfl

theorem honest_entry_messages (w : 4 ≤ bus) (count : UInt64) (small : count.toNat<2^32) (done : Bool) :
    ∃ p : Ports (Message bus) 1 1, (batchEntry.toConcrete bus).toAbstract.relation p ∧
      p.receive 0=busMessage bus 0 0 [count] ∧ p.send 0=busMessage bus 0 (if done then 2 else 1) [0,count] := by
  let f := entryFrame count.toNat done
  obtain ⟨send,recv,se,re⟩ := batchEntry.ports_exist bus f
  let p : Ports (Message bus) 1 1 := ⟨send,recv⟩
  have valid : (batchEntry.toConcrete bus).toAbstract.relation p :=
    ⟨f,entryFrame_holds _ small done,by funext row; exact Fin.elim0 row,se,re⟩
  have nc := congrFun re ((0 : Fin 1),⟨2,by omega⟩)
  change evalWord (bitRange 0 32) f.toField = word_to_F128 (p.receive 0 ⟨2,by omega⟩) at nc
  rw [bitRange_sliceWord f 0 32 (by decide) (by decide),show sliceWord f 0 32=count from entryFrame_count count small done] at nc
  have incoming := word_to_F128_injective nc.symm
  have sel := congrFun se ((0 : Fin 1),⟨1,by omega⟩)
  change evalWord (batchSelector 64) f.toField = word_to_F128 (p.send 0 ⟨1,by omega⟩) at sel
  rw [batchSelector_eval f (⟨64,by decide⟩ : Fin 128)] at sel
  have target : p.send 0 ⟨1,by omega⟩=if done then 2 else 1 := by
    apply word_to_F128_injective
    rw [←sel]
    cases done <;> simp [f,entryFrame,bitField]
  refine ⟨p,valid,?_,?_⟩
  · funext j
    by_cases inside : j.val<3
    · obtain ⟨n,hn⟩ := j
      interval_cases n
      · exact received_constant batchEntry p valid (0 : Fin 1) _ 0 rfl
      · exact received_constant batchEntry p valid (0 : Fin 1) _ 0 rfl
      · exact incoming
    · have zero := received_constant batchEntry p valid (0 : Fin 1) j 0 (by simp [batchEntry,Array.getD,inside])
      rw [zero]
      exact (busMessage_padding _ _ [count] j (by change 3 ≤ j.val; omega)).symm
  · funext j
    by_cases inside : j.val<4
    · obtain ⟨n,hn⟩ := j
      interval_cases n
      · exact sent_constant batchEntry p valid (0 : Fin 1) _ 0 rfl
      · exact target
      · exact batchEntry_start_address (by omega) p valid
      · exact (batchEntry_count_link w p valid).trans incoming
    · have zero := sent_constant batchEntry p valid (0 : Fin 1) j 0 (by simp [batchEntry,Array.getD,inside])
      rw [zero]
      exact (busMessage_padding _ _ [0,count] j (by change 4 ≤ j.val; omega)).symm

end RCSModel.XMSS.Production
end
