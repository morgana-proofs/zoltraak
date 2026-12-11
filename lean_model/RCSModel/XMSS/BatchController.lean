module

public import RCSModel.XMSS.LoopAdditions
public import RCSModel.Recursive.ComponentsSlices

/-! The actual batch controller's authenticated messages and ordinary arithmetic. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

def batchNext (rows : Array (Array BitForm)) : R1cs where
  witnessWords := 5
  bitWords := 5
  boolean := rows
  native := #[]
  sends := #[#[.constant 0, .constant 3, bitRange 0 32],
    #[.constant 0, batchSelector 256, bitRange 192 32, bitRange 128 32]]
  receives := #[#[.constant 0, .constant 1, bitRange 0 32, bitRange 64 32]]

/-- Exhaustive semantic classification of all259 optimized controller rows. -/
def batchCanonicalRow (row : Nat) : Array BitForm :=
  if row < 32 then zeroRow (160+row)
  else if row < 64 then zeroRow (64+row)
  else if inside : row < 97 then
    addRow 32 (wordBitForm 128 32) (constantBitForm 1) (wordBitForm 64 32) ⟨row-64,by omega⟩
  else if row < 129 then zeroRow (row-65)
  else if row < 161 then zeroRow (95+row)
  else if inside : row < 194 then
    addRow 32 (wordBitForm 0 32) (constantBitForm 1) (wordBitForm 192 32) ⟨row-161,by omega⟩
  else if row < 257 then zeroRow (63+row)
  else if row = 257 then #[⟨true,#[256]⟩,⟨false,#[256]⟩,{}]
  else #[⟨false,#[256]⟩,⟨true,#[256]⟩,{}]

structure CertifiedBatchController (program : CheckedProgram) : Type where
  rows : Array (Array BitForm)
  identity : program.data.components[1]? = some (.r1cs (batchNext rows))
  count : AddSlice (batchNext rows) 32 (wordBitForm 128 32) (constantBitForm 1) (wordBitForm 64 32)
  address : AddSlice (batchNext rows) 32 (wordBitForm 0 32) (constantBitForm 1) (wordBitForm 192 32)
  rowCount : rows.size = 259
  allRows : ∀ row : Fin rows.size, sameRow rows[row.val] (batchCanonicalRow row.val) = true

def certifyBatchController (program : CheckedProgram) : Except String (CertifiedBatchController program) := do
  let source ← sourceComponent program 1
  let rows := source.component.boolean
  if identity : program.data.components[1]? = some (.r1cs (batchNext rows)) then
    if rowCount : rows.size = 259 then
      if allRows : ∀ row : Fin rows.size, sameRow rows[row.val] (batchCanonicalRow row.val) = true then
        return ⟨rows, identity,
          ← checkAddSlice (batchNext rows) 64 32 (wordBitForm 128 32) (constantBitForm 1) (wordBitForm 64 32),
          ← checkAddSlice (batchNext rows) 161 32 (wordBitForm 0 32) (constantBitForm 1) (wordBitForm 192 32),
          rowCount, allRows⟩
      else throw "XMSS batch controller row classification changed"
    else throw "XMSS batch controller row count changed"
  else throw "XMSS batch controller port/frame layout changed"

/-- All values in this rule are actual authenticated send/receive words. -/
structure BatchStepRule (width : 4 ≤ bus) (ports : AbstractPermCS.Ports (Message bus) 2 1) : Prop where
  incomingTag : ports.receive 0 ⟨0, by omega⟩ = 0
  incomingId : ports.receive 0 ⟨1, by omega⟩ = 1
  verifyTag : ports.send 0 ⟨0, by omega⟩ = 0
  verifyId : ports.send 0 ⟨1, by omega⟩ = 3
  nextTag : ports.send 1 ⟨0, by omega⟩ = 0
  nextId : ports.send 1 ⟨1, by omega⟩ = 1 ∨ ports.send 1 ⟨1, by omega⟩ = 2
  verifyAddress : ports.send 0 ⟨2, by omega⟩ = ports.receive 0 ⟨2, by omega⟩
  countBound : (ports.receive 0 ⟨3, by omega⟩).toNat < 2^32
  remainingBound : (ports.send 1 ⟨3, by omega⟩).toNat < 2^32
  addressBound : (ports.receive 0 ⟨2, by omega⟩).toNat < 2^32
  nextAddressBound : (ports.send 1 ⟨2, by omega⟩).toNat < 2^32
  remaining : (ports.send 1 ⟨3, by omega⟩).toNat+1 = (ports.receive 0 ⟨3, by omega⟩).toNat
  nextAddress : (ports.receive 0 ⟨2, by omega⟩).toNat+1 = (ports.send 1 ⟨2, by omega⟩).toNat

/-- Soundness of the actual batch controller, without assuming honest advice. -/
theorem batchNext_sound {rows : Array (Array BitForm)}
    (count : AddSlice (batchNext rows) 32 (wordBitForm 128 32) (constantBitForm 1) (wordBitForm 64 32))
    (address : AddSlice (batchNext rows) 32 (wordBitForm 0 32) (constantBitForm 1) (wordBitForm 192 32))
    (width : 4 ≤ bus) (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((batchNext rows).toConcrete bus).toAbstract.relation ports) : BatchStepRule width ports := by
  have tags : ports.receive 0 ⟨0, by omega⟩ = 0 ∧ ports.receive 0 ⟨1, by omega⟩ = 1 ∧
      ports.send 0 ⟨0, by omega⟩ = 0 ∧ ports.send 0 ⟨1, by omega⟩ = 3 ∧
      ports.send 1 ⟨0, by omega⟩ = 0 := by
    exact ⟨received_constant (batchNext rows) ports valid ⟨0, by simp [batchNext]⟩ _ 0 rfl,
      received_constant (batchNext rows) ports valid ⟨0, by simp [batchNext]⟩ _ 1 rfl,
      sent_constant (batchNext rows) ports valid ⟨0, by simp [batchNext]⟩ _ 0 rfl,
      sent_constant (batchNext rows) ports valid ⟨0, by simp [batchNext]⟩ _ 3 rfl,
      sent_constant (batchNext rows) ports valid ⟨1, by simp [batchNext]⟩ _ 0 rfl⟩
  have verifyAddress : ports.send 0 ⟨2, by omega⟩ = ports.receive 0 ⟨2, by omega⟩ :=
    sent_received_same (batchNext rows) ports valid ⟨0, by simp [batchNext]⟩ ⟨0, by simp [batchNext]⟩ _ _ rfl
  obtain ⟨frame, holds, _, sent, received⟩ := valid
  have oldCount := congrFun received ((0 : Fin 1),⟨3, by omega⟩)
  have newCount := congrFun sent ((1 : Fin 2),⟨3, by omega⟩)
  have oldAddress := congrFun received ((0 : Fin 1),⟨2, by omega⟩)
  have newAddress := congrFun sent ((1 : Fin 2),⟨2, by omega⟩)
  change evalWord (bitRange 64 32) frame.toField = _ at oldCount
  change evalWord (bitRange 128 32) frame.toField = _ at newCount
  change evalWord (bitRange 0 32) frame.toField = _ at oldAddress
  change evalWord (bitRange 192 32) frame.toField = _ at newAddress
  have co := word_to_F128_injective ((bitRange_sliceWord frame 64 32 (by decide) (by change 96 ≤ 320; decide)).symm.trans oldCount)
  have cn := word_to_F128_injective ((bitRange_sliceWord frame 128 32 (by decide) (by change 160 ≤ 320; decide)).symm.trans newCount)
  have ao := word_to_F128_injective ((bitRange_sliceWord frame 0 32 (by decide) (by change 32 ≤ 320; decide)).symm.trans oldAddress)
  have an := word_to_F128_injective ((bitRange_sliceWord frame 192 32 (by decide) (by change 224 ≤ 320; decide)).symm.trans newAddress)
  have target : ports.send 1 ⟨1, by omega⟩ = 1 ∨ ports.send 1 ⟨1, by omega⟩ = 2 := by
    have equation := congrFun sent ((1 : Fin 2),⟨1, by omega⟩)
    change evalWord (batchSelector 256) frame.toField = _ at equation
    rw [batchSelector_eval frame (⟨256, by decide⟩ : Fin 320)] at equation
    split_ifs at equation
    · exact Or.inl (word_to_F128_injective equation.symm)
    · exact Or.inr (word_to_F128_injective equation.symm)
  refine ⟨tags.1,tags.2.1,tags.2.2.1,tags.2.2.2.1,tags.2.2.2.2,target,verifyAddress,?_,?_,?_,?_,?_,?_⟩
  · rw [← co]; exact sliceWord_bound frame 64 32 (by decide)
  · rw [← cn]; exact sliceWord_bound frame 128 32 (by decide)
  · rw [← ao]; exact sliceWord_bound frame 0 32 (by decide)
  · rw [← an]; exact sliceWord_bound frame 192 32 (by decide)
  · rw [← cn, ← co]
    apply addRows_sum (by decide) _ _ _ frame _ _ _ (count.equations frame holds)
      (sliceWord_bound frame 128 32 (by decide)) (by decide) (sliceWord_bound frame 64 32 (by decide))
    · intro i hi; exact wordBitForm_sliceWord frame 128 32 (by decide) (by change 160 ≤ 320; decide) i hi
    · intro i _; exact constantBitForm_eval frame 1 i
    · intro i hi; exact wordBitForm_sliceWord frame 64 32 (by decide) (by change 96 ≤ 320; decide) i hi
  · rw [← ao, ← an]
    apply addRows_sum (by decide) _ _ _ frame _ _ _ (address.equations frame holds)
      (sliceWord_bound frame 0 32 (by decide)) (by decide) (sliceWord_bound frame 192 32 (by decide))
    · intro i hi; exact wordBitForm_sliceWord frame 0 32 (by decide) (by change 32 ≤ 320; decide) i hi
    · intro i _; exact constantBitForm_eval frame 1 i
    · intro i hi; exact wordBitForm_sliceWord frame 192 32 (by decide) (by change 224 ≤ 320; decide) i hi

end RCSModel.XMSS.Production
