module

public import RCSModel.XMSS.Bindings

/-! The checksum-and-state terminal of the eight-block WOTS formatter. -/

set_option maxRecDepth 4096

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def wotsDone : R1cs where
  witnessWords := 33
  bitWords := 33
  boolean := Array.ofFn fun i : Fin 196 =>
    if i.val < 4 then zeroRow i.val (decide (i.val = 3))
    else zeroRow (252+i.val)
      (if i.val < 132 then false else (BitVec.ofNat 64 133).getLsbD (i.val-132))
  native := #[]
  sends := #[]
  receives := #[
    #[.constant 0, .constant 10, .witness 0, .witness 1, .witness 2, .witness 3,
      .affine #[], .affine #[], .witness 6, .witness 7, .witness 8, .witness 9],
    #[.constant 8386112019808603480, .constant 10, .witness 0] ++
      (Array.ofFn fun i : Fin 25 => PortWord.witness (8+i.val))]

structure CertifiedWotsTerminal (program : CheckedProgram) : Type where
  identity : program.data.components[10]? = some (.r1cs wotsDone)

def certifyWotsTerminal (program : CheckedProgram) : Except String (CertifiedWotsTerminal program) :=
  if identity : program.data.components[10]? = some (.r1cs wotsDone) then
    .ok ⟨identity⟩
  else .error "XMSS wots_done descriptor changed"

/-- The terminal block counter's four low bits encode eight. -/
theorem wotsDone_block (frame : Fin 2112 → ZMod 2)
    (holds : (wotsDone.toConcrete bus).boolean.Holds frame) (i : Fin 4) :
    frame ⟨i.val, by omega⟩ = if i.val = 3 then 1 else 0 := by
  have equation := zeroRow_sound wotsDone ⟨i.val, by change i.val < 196; omega⟩
    ⟨i.val, by change i.val < 2112; omega⟩ (decide (i.val = 3))
    (by change wotsDone.boolean[i.val] = _; simp [wotsDone, i.isLt]) frame holds
  convert equation using 1
  · exact congrArg frame (Fin.ext rfl)
  · simp only [decide_eq_true_eq]

/-- All 128 remaining digest bits are zero at the end of the WOTS loop. -/
theorem wotsDone_digest_empty (frame : Fin 2112 → ZMod 2)
    (holds : (wotsDone.toConcrete bus).boolean.Holds frame) (i : Fin 128) :
    frame ⟨256+i.val, by omega⟩ = 0 := by
  apply zeroRow_sound wotsDone ⟨4+i.val, by change 4+i.val < 196; omega⟩
    ⟨256+i.val, by change 256+i.val < 2112; omega⟩ false _ frame holds
  change wotsDone.boolean[4+i.val]' (by change 4+i.val < 196; omega) = _
  have first : ¬ 4+i.val < 4 := by omega
  have middle : 4+i.val < 132 := by omega
  have address : 252+(4+i.val) = 256+i.val := by omega
  simp [wotsDone, first, middle, address]

/-- All 64 bits of the running checksum encode exactly 133. -/
theorem wotsDone_checksum (frame : Fin 2112 → ZMod 2)
    (holds : (wotsDone.toConcrete bus).boolean.Holds frame) (i : Fin 64) :
    frame ⟨384+i.val, by omega⟩ = if (BitVec.ofNat 64 133).getLsbD i.val then 1 else 0 := by
  apply zeroRow_sound wotsDone ⟨132+i.val, by change 132+i.val < 196; omega⟩
    ⟨384+i.val, by change 384+i.val < 2112; omega⟩
    ((BitVec.ofNat 64 133).getLsbD i.val) _ frame holds
  change wotsDone.boolean[132+i.val]' (by change 132+i.val < 196; omega) = _
  have first : ¬ 132+i.val < 4 := by omega
  have middle : ¬ 132+i.val < 132 := by omega
  have address : 252+(132+i.val) = 384+i.val := by omega
  simp [wotsDone, first, middle, address]

/-- The returned leaf is exactly the first two words of the separately balanced state. -/
theorem wotsDone_returns_state (width : 12 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 0 2)
    (valid : (wotsDone.toConcrete bus).toAbstract.relation ports) :
    ports.receive 0 ⟨10, by omega⟩ = ports.receive 1 ⟨3, by omega⟩ ∧
    ports.receive 0 ⟨11, by omega⟩ = ports.receive 1 ⟨4, by omega⟩ := by
  obtain ⟨frame, _, received⟩ := port_bindings wotsDone ports valid
  constructor
  · apply word_to_F128_injective
    have left := received ⟨0, by decide⟩ ⟨10, by omega⟩
    have right := received ⟨1, by decide⟩ ⟨3, by omega⟩
    change word_to_F128 (ports.receive 0 ⟨10, by omega⟩) = evalWord (.witness 8) frame at left
    change word_to_F128 (ports.receive 1 ⟨3, by omega⟩) = evalWord (.witness 8) frame at right
    exact left.trans right.symm
  · apply word_to_F128_injective
    have left := received ⟨0, by decide⟩ ⟨11, by omega⟩
    have right := received ⟨1, by decide⟩ ⟨4, by omega⟩
    change word_to_F128 (ports.receive 0 ⟨11, by omega⟩) = evalWord (.witness 9) frame at left
    change word_to_F128 (ports.receive 1 ⟨4, by omega⟩) = evalWord (.witness 9) frame at right
    exact left.trans right.symm

end RCSModel.XMSS.Production
