module

public import RCSModel.XMSS.WordSlices
public import RCSModel.XMSS.HonestPathRows
public import RCSModel.XMSS.HonestEntryMessages

/-! The terminal batch call accepts every address with a zero remaining
count. The other message words are zero padding on the actual port matrix. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

theorem honest_done_message (w : 4 ≤ bus) (address : UInt64) :
    ∃ p : Ports (Message bus) 0 1, (batchDone.toConcrete bus).toAbstract.relation p ∧
      p.receive 0 = busMessage bus 0 2 [address,0] := by
  let words : Fin 2 → Nat := fun i => if i.val=0 then address.toNat else 0
  let f := natFrame words
  have good : (batchDone.toConcrete bus).boolean.Holds f := by
    funext row
    change Fin 64 at row
    change RowSatisfied f (batchDone.boolean[row.val])
    have shape : batchDone.boolean[row.val]=zeroRow (64+row.val) := by simp [batchDone]
    rw [shape]
    apply zeroRow_honest f (⟨64+row.val,by omega⟩ : Fin 128)
    exact natFrame_high_bit words (1 : Fin 2) 0 (by simp [words]) row (by omega)
  obtain ⟨send,recv,se,re⟩ := batchDone.ports_exist bus f
  let p : Ports (Message bus) 0 1 := ⟨send,recv⟩
  have valid : (batchDone.toConcrete bus).toAbstract.relation p :=
    ⟨f,good,by funext row; exact Fin.elim0 row,se,re⟩
  have input := congrFun re ((0 : Fin 1),⟨2,by omega⟩)
  change evalWord (.witness 0) f.toField = word_to_F128 (p.receive 0 ⟨2,by omega⟩) at input
  have bits := word_to_F128_injective ((witness_port_evaluation (words := 2) f (0 : Fin 2)).symm.trans input)
  have addr : (packedFrame (frameWord f (0 : Fin 2)))=address := by
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [frameWord_getLsbD f (0 : Fin 2) i hi]
    have bit := natFrame_bit words (0 : Fin 2) ⟨i,hi⟩
    change f ⟨0+i,by omega⟩=bitField (address.toNat.testBit i) at bit
    change decide (f ⟨0+i,by omega⟩ ≠ 0) = _
    rw [bit,bitField_nonzero_eq]
    rfl
  have fields := batchDone_receipt w p valid
  refine ⟨p,valid,?_⟩
  funext j
  by_cases inside : j.val<4
  · obtain ⟨n,hn⟩ := j
    interval_cases n
    · exact fields.1
    · exact fields.2.1
    · exact bits.symm.trans addr
    · exact fields.2.2
  · have zero := received_constant batchDone p valid (0 : Fin 1) j 0 (by simp [batchDone,Array.getD,inside])
    rw [zero]
    exact (busMessage_padding _ _ [address,0] j (by change 4 ≤ j.val; omega)).symm

end RCSModel.XMSS.Production
end
