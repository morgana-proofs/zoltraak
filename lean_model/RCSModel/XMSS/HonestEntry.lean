module

public import RCSModel.XMSS.BatchEntry
public import RCSModel.Extraction.PortLowering
public import RCSModel.Recursive.ComponentsSlices

/-! An actual satisfying entry visit, built from the requested public count. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

def entryFrame (count : Nat) (done : Bool) : Frame 128 :=
  fun column => if column.val < 64 then bitField (count.testBit column.val)
    else if column.val = 64 then bitField done else 0

private theorem high_bit {n : Nat} (bound : n < 2^32) (i : Nat) (high : 32 ≤ i) :
    n.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide : 0 < 2) high))

/-- Entry's actual constraint matrices admit the natural two-word honest witness. -/
theorem entryFrame_holds (count : Nat) (bound : count < 2^32) (done : Bool) :
    (batchEntry.toConcrete bus).boolean.Holds (entryFrame count done) := by
  funext row
  change Fin 97 at row
  change evalBitForm ((batchEntry.boolean[row.val]).getD 0 {}) (entryFrame count done) *
    evalBitForm ((batchEntry.boolean[row.val]).getD 1 {}) (entryFrame count done) =
    evalBitForm ((batchEntry.boolean[row.val]).getD 2 {}) (entryFrame count done)
  have term (column : Fin 128) (value : Bool) :
      evalBitForm ⟨value,#[column.val]⟩ (entryFrame count done) =
        entryFrame count done column + if value then 1 else 0 :=
    singleton_eval column (entryFrame count done) value
  have rowBound : row.val < 97 := row.isLt
  by_cases low : row.val < 32
  · have shape : batchEntry.boolean[row.val] = zeroRow (32+row.val) := by simp [batchEntry, low]
    erw [shape]
    change evalBitForm {} _ * evalBitForm {} _ = evalBitForm ⟨false,#[32+row.val]⟩ _
    rw [evalBitForm_zero, zero_mul, term ⟨32+row.val,by omega⟩ false]
    have high : count.testBit (32+row.val) = false := high_bit bound (32+row.val) (by omega)
    simp [entryFrame, high, show 32+row.val < 64 by omega, bitField]
  · by_cases middle : row.val < 95
    · have shape : batchEntry.boolean[row.val] = zeroRow (33+row.val) := by simp [batchEntry, low, middle]
      erw [shape]
      change evalBitForm {} _ * evalBitForm {} _ = evalBitForm ⟨false,#[33+row.val]⟩ _
      rw [evalBitForm_zero, zero_mul, term ⟨33+row.val,by omega⟩ false]
      simp [entryFrame, show ¬33+row.val < 64 by omega, show 33+row.val ≠ 64 by omega]
    · have tail : row.val = 95 ∨ row.val = 96 := by omega
      rcases tail with h | h
      · have shape : batchEntry.boolean[row.val] = #[⟨true,#[64]⟩,⟨false,#[64]⟩,{}] := by simp [batchEntry, h]
        erw [shape]
        change evalBitForm ⟨true,#[64]⟩ _ * evalBitForm ⟨false,#[64]⟩ _ = evalBitForm {} _
        rw [term ⟨64,by decide⟩ true, term ⟨64,by decide⟩ false, evalBitForm_zero]
        cases done <;> norm_num [entryFrame, bitField]; decide
      · have shape : batchEntry.boolean[row.val] = #[⟨false,#[64]⟩,⟨true,#[64]⟩,{}] := by simp [batchEntry, h]
        erw [shape]
        change evalBitForm ⟨false,#[64]⟩ _ * evalBitForm ⟨true,#[64]⟩ _ = evalBitForm {} _
        rw [term ⟨64,by decide⟩ false, term ⟨64,by decide⟩ true, evalBitForm_zero]
        cases done <;> norm_num [entryFrame, bitField]; decide

/-- The reconstructed incoming count is exactly the requested public UInt64. -/
theorem entryFrame_count (count : UInt64) (bound : count.toNat < 2^32) (done : Bool) :
    sliceWord (entryFrame count.toNat done) 0 32 = count := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases low : i < 32
  · rw [sliceWord_testBit _ 0 32 (by decide) (by decide) ⟨i,low⟩]
    have binary (flag : Bool) : decide (bitField flag ≠ 0) = flag := by cases flag <;> decide
    simpa [entryFrame, show i < 64 by omega] using binary (count.toNat.testBit i)
  · rw [high_bit (sliceWord_bound _ 0 32 (by decide)) i (by omega), high_bit bound i (by omega)]

/-- Actual local-relation completeness for the entry component and its public count. -/
theorem batchEntry_honest_visit (width : 3 ≤ bus) (count : UInt64)
    (bound : count.toNat < 2^32) (done : Bool) :
    ∃ ports : AbstractPermCS.Ports (Message bus) 1 1,
      (batchEntry.toConcrete bus).toAbstract.relation ports ∧ ports.receive 0 ⟨2,by omega⟩ = count := by
  let frame := entryFrame count.toNat done
  obtain ⟨sent,received,sentEq,receivedEq⟩ := batchEntry.ports_exist bus frame
  let ports : AbstractPermCS.Ports (Message bus) 1 1 := ⟨sent,received⟩
  refine ⟨ports, ?_, ?_⟩
  · refine ⟨frame,entryFrame_holds _ bound done,?_,sentEq,receivedEq⟩
    funext row
    exact Fin.elim0 row
  · apply word_to_F128_injective
    have equation := congrFun receivedEq ((0 : Fin 1),⟨2,by omega⟩)
    change evalWord (bitRange 0 32) frame.toField = word_to_F128 (ports.receive 0 ⟨2,by omega⟩) at equation
    rw [← equation,bitRange_sliceWord frame 0 32 (by decide) (by decide)]
    rw [show sliceWord frame 0 32 = count from entryFrame_count count bound done]

end RCSModel.XMSS.Production
