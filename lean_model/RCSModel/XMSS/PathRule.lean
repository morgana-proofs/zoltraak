module

public import RCSModel.XMSS.PathSwap
public import RCSModel.XMSS.PathProgress
public import RCSModel.XMSS.PathTarget

/-! Local Merkle-path rule of the production component, stated solely in its
actual call messages. It applies to every satisfying frame. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

structure PathStepRule (width : 13 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1) : Prop where
  hashTarget : ports.send 0 ⟨1,by omega⟩ = 17
  nextTarget : ports.send 1 ⟨1,by omega⟩ =
    if (ports.send 1 ⟨4,by omega⟩).toNat.testBit 38 then 12 else 11
  progress : (ports.receive 0 ⟨4,by omega⟩).toNat / 2^33 + 1 =
      (ports.send 1 ⟨4,by omega⟩).toNat / 2^33
  index : (ports.send 1 ⟨4,by omega⟩).toNat % 2^32 =
      (ports.receive 0 ⟨4,by omega⟩).toNat / 2 % 2^31
  header : ∃ level : UInt64, 1 ≤ level.toNat ∧ level.toNat ≤ 32 ∧
      (ports.send 1 ⟨4,by omega⟩).toBitVec =
        advancePathContext (ports.receive 0 ⟨4,by omega⟩).toBitVec level.toBitVec ∧
      (ports.send 0 ⟨4,by omega⟩).toBitVec =
        pathHashHeader (ports.receive 0 ⟨4,by omega⟩).toBitVec level.toBitVec
  children : ∃ sibling0 sibling1 : UInt64,
      let swap := (ports.receive 0 ⟨4,by omega⟩).toNat.testBit 0
      ports.send 0 ⟨5,by omega⟩ = (if swap then sibling0 else ports.receive 0 ⟨5,by omega⟩) ∧
      ports.send 0 ⟨6,by omega⟩ = (if swap then sibling1 else ports.receive 0 ⟨6,by omega⟩) ∧
      ports.send 0 ⟨7,by omega⟩ = (if swap then ports.receive 0 ⟨5,by omega⟩ else sibling0) ∧
      ports.send 0 ⟨8,by omega⟩ = (if swap then ports.receive 0 ⟨6,by omega⟩ else sibling1)
  hashResult : ports.send 0 ⟨11,by omega⟩ = ports.send 1 ⟨5,by omega⟩ ∧
      ports.send 0 ⟨12,by omega⟩ = ports.send 1 ⟨6,by omega⟩
  rootResult : ports.send 1 ⟨7,by omega⟩ = ports.receive 0 ⟨7,by omega⟩ ∧
      ports.send 1 ⟨8,by omega⟩ = ports.receive 0 ⟨8,by omega⟩

/-- The certificate identifies and checks source rows; this theorem derives the
word-level path rule without assuming that their witness generator was run. -/
theorem pathStep_sound {program : CheckedProgram} (certificate : CertifiedPathStep program)
    (width : 13 ≤ bus) (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((pathStep certificate.rows).toConcrete bus).toAbstract.relation ports) :
    PathStepRule width ports where
  hashTarget := sent_constant (pathStep certificate.rows) ports valid (0 : Fin 2) _ 17 rfl
  nextTarget := pathStep_target_context (by omega) ports valid
  progress := (pathStep_context_progress certificate (by omega) ports valid).1
  index := (pathStep_context_progress certificate (by omega) ports valid).2
  header := pathStep_header_context certificate (by omega) ports valid
  children := pathStep_swaps certificate (by omega) ports valid
  hashResult := pathStep_hash_link width ports valid
  rootResult := pathStep_return_link (by omega) ports valid

/-- The selector calls the terminal exactly when this step reaches level 32. -/
theorem pathStep_terminal_iff {program : CheckedProgram} (certificate : CertifiedPathStep program)
    (width : 13 ≤ bus) (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((pathStep certificate.rows).toConcrete bus).toAbstract.relation ports) :
    ports.send 1 ⟨1,by omega⟩ = 12 ↔ (ports.send 1 ⟨4,by omega⟩).toNat / 2^33 = 32 := by
  have rule := pathStep_sound certificate width ports valid
  have incoming : (ports.receive 0 ⟨4,by omega⟩).toNat < 2^38 := by
    obtain ⟨frame,_,_,_,received⟩ := valid
    change Frame 960 at frame
    have equation := congrFun received ((0 : Fin 1),⟨4,by omega⟩)
    change evalWord (bitRange 128 38) frame.toField = _ at equation
    have word := word_to_F128_injective
      ((bitRange_sliceWord frame 128 38 (by decide) (by decide)).symm.trans equation)
    rw [← word]
    exact sliceWord_bound frame 128 38 (by decide)
  have nextBound : (ports.send 1 ⟨4,by omega⟩).toNat / 2^33 ≤ 32 := by
    have progress := rule.progress
    omega
  have bit : (ports.send 1 ⟨4,by omega⟩).toNat.testBit 38 =
      decide ((ports.send 1 ⟨4,by omega⟩).toNat / 2^33 = 32) := by
    rw [show 38=5+33 by decide,← Nat.testBit_div_two_pow]
    by_cases last : (ports.send 1 ⟨4,by omega⟩).toNat / 2^33 = 32
    · rw [last]
      decide
    · have small : (ports.send 1 ⟨4,by omega⟩).toNat / 2^33 < 2^5 := by omega
      rw [Nat.testBit_lt_two_pow small]
      simp only [last,decide_false]
  rw [rule.nextTarget,bit]
  by_cases last : (ports.send 1 ⟨4,by omega⟩).toNat / 2^33 = 32
  · simp only [last,decide_true,↓reduceIte]
  · simp only [last,decide_false]
    decide

end RCSModel.XMSS.Production
