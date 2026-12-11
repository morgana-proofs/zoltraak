module

public import RCSModel.XMSS.AffineBits

/-! Entry's branch choice is advice; child rules, not the generator, enforce termination. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def batchSelector (column : Nat) : PortWord :=
  .affine #[⟨true, #[column]⟩, ⟨false, #[column]⟩]

/-- The two-bit selector chooses only batch_next or batch_done for every bit frame. -/
theorem batchSelector_eval {wires : Nat} (frame : Frame wires) (column : Fin wires) :
    evalWord (batchSelector column.val) frame.toField =
      if frame column = 0 then word_to_F128 1 else word_to_F128 2 := by
  rw [batchSelector, affine_port_evaluation]
  have low := singleton_eval column frame true
  have high := singleton_eval column frame false
  change evalBitForm ⟨true, #[column.val]⟩ frame = frame column + 1 at low
  change evalBitForm ⟨false, #[column.val]⟩ frame = frame column + 0 at high
  change basis 0 * embedF2 (evalBitForm ⟨true, #[column.val]⟩ frame) +
    (basis 1 * embedF2 (evalBitForm ⟨false, #[column.val]⟩ frame) + 0) = _
  rw [low, high]
  have options : frame column = 0 ∨ frame column = 1 := by
    generalize frame column = a
    revert a
    decide
  rcases options with h | h
  · simp [h, basis]
  · have two : (1 : ZMod 2)+1 = 0 := by decide
    simp [h, two, basis]

def batchEntry : R1cs where
  witnessWords := 2
  bitWords := 2
  boolean := Array.ofFn fun i : Fin 97 =>
    if i.val < 32 then zeroRow (32+i.val)
    else if i.val < 95 then zeroRow (33+i.val)
    else if i.val = 95 then #[⟨true, #[64]⟩, ⟨false, #[64]⟩, {}]
    else #[⟨false, #[64]⟩, ⟨true, #[64]⟩, {}]
  native := #[]
  sends := #[#[.constant 0, batchSelector 64, .constant 0, bitRange 0 32]]
  receives := #[#[.constant 0, .constant 0, bitRange 0 32]]

structure CertifiedBatchEntry (program : CheckedProgram) : Type where
  identity : program.data.components[0]? = some (.r1cs batchEntry)

def certifyBatchEntry (program : CheckedProgram) : Except String (CertifiedBatchEntry program) :=
  if identity : program.data.components[0]? = some (.r1cs batchEntry) then .ok ⟨identity⟩
  else .error "XMSS batch entry descriptor changed"

/-- The root count is constrained to32bits, independently of branch advice. -/
theorem batchEntry_count_bound (frame : Fin 128 → ZMod 2)
    (holds : (batchEntry.toConcrete bus).boolean.Holds frame) (i : Fin 32) :
    frame ⟨32+i.val, by omega⟩ = 0 := by
  apply zeroRow_sound batchEntry ⟨i.val, by change i.val < 97; omega⟩
    ⟨32+i.val, by change 32+i.val < 128; omega⟩ false _ frame holds
  change batchEntry.boolean[i.val]'(by change i.val < 97; omega) = _
  simp [batchEntry, i.isLt]

/-- The first recursive batch call starts at public row address zero. -/
theorem batchEntry_start_address (width : 3 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 1 1)
    (valid : (batchEntry.toConcrete bus).toAbstract.relation ports) :
    ports.send 0 ⟨2, by omega⟩ = 0 :=
  sent_constant batchEntry ports valid ⟨0, by decide⟩ _ 0 rfl

/-- The exact requested count is passed to the recursive batch call. -/
theorem batchEntry_count_link (width : 4 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 1 1)
    (valid : (batchEntry.toConcrete bus).toAbstract.relation ports) :
    ports.send 0 ⟨3, by omega⟩ = ports.receive 0 ⟨2, by omega⟩ :=
  sent_received_same batchEntry ports valid ⟨0, by decide⟩ ⟨0, by decide⟩ _ _ rfl

/-- Arbitrary satisfying frames cannot redirect the entry call to another component. -/
theorem batchEntry_targets (width : 2 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 1 1)
    (valid : (batchEntry.toConcrete bus).toAbstract.relation ports) :
    ports.send 0 ⟨1, by omega⟩ = 1 ∨ ports.send 0 ⟨1, by omega⟩ = 2 := by
  obtain ⟨frame, _, _, sent, _⟩ := valid
  have equation := congrFun sent ((0 : Fin 1),⟨1, by omega⟩)
  change evalWord (batchSelector 64) frame.toField = word_to_F128 (ports.send 0 ⟨1, by omega⟩) at equation
  rw [batchSelector_eval frame (⟨64, by decide⟩ : Fin 128)] at equation
  split_ifs at equation
  · exact Or.inl (word_to_F128_injective equation.symm)
  · exact Or.inr (word_to_F128_injective equation.symm)

end RCSModel.XMSS.Production
