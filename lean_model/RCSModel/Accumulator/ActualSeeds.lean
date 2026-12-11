module

public import RCSModel.Accumulator.RecordBinding

/-! The actual chained record hashes supply the pinned compiler's complete
seed-family interface. All reference and binding laws are proved here. -/
@[expose] public section
namespace RCSModel.Accumulator.FoldSeed

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Rom LeanVM.Protocol.KeccakGkr PublicPrefix TensorSemantics OracleComp
open scoped ENNReal

theorem record_kind_bound (child : FoldChild) (record : Record) (member : record ∈ child.records) :
    record.1 < UInt64.size := by
  simp only [FoldChild.records,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with (rfl | rfl | rfl) | member
  · exact (by decide : 0 < UInt64.size)
  · exact (by decide : 1 < UInt64.size)
  · exact (by decide : 2 < UInt64.size)
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp member
    exact (by decide : 3 < UInt64.size)

theorem records_bytes_inj (left right : List Record)
    (lbound : ∀ record ∈ left, record.1 < UInt64.size)
    (rbound : ∀ record ∈ right, record.1 < UInt64.size)
    (equal : left.map recordData = right.map recordData) : left = right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons _ _ => simp at equal
  | cons record records ih =>
    cases right with
    | nil => simp at equal
    | cons other others =>
      have parts := List.cons.inj equal
      have head := recordData_inj (lbound record (by simp)) (rbound other (by simp)) parts.1
      subst other
      exact congrArg (record::·) (ih others (fun r mem ↦ lbound r (by simp [mem]))
        (fun r mem ↦ rbound r (by simp [mem])) parts.2)

theorem relabeled_binding (s : Shape) (H : Bytes → Option Digest256) (injective : AnswersInj H)
    (left right : Children s) (answers answers' : List Digest256)
    (first : Answered H (relabeled s left.val) answers) (second : Answered H (relabeled s right.val) answers')
    (equal : (relabeled s left.val).fin answers = (relabeled s right.val).fin answers') : left = right := by
  have last := congrArg laneDigest equal
  rw [relabeled_fin,relabeled_fin,laneDigest_seedInput,laneDigest_seedInput] at last
  have chain := answered_chain H s left.val answers first
  have chain' := answered_chain H s right.val answers' second
  rw [← last] at chain'
  have binding := chain.binding injective chain'
  have bounds (cs : List FoldChild) (record : Record) (member : record ∈ cs.flatMap FoldChild.records) :
      record.1 < UInt64.size := by
    obtain ⟨child,_,present⟩ := List.mem_flatMap.mp member
    exact record_kind_bound child record present
  have records := records_bytes_inj _ _ (bounds left.val) (bounds right.val) binding.2
  exact Subtype.ext (children_records_inj s left.val right.val left.property.2 right.property.2 records)

/-- Native record/link hashing, with the proved zero-capacity input relabeling
as the final permutation view. Only byte offsets 8 and 40 are required. -/
noncomputable def seeds (s : Shape) : Seeds (Children s) where
  seed := fun children ↦ relabeled s children.val
  root := fun children ↦ PublicPrefix.root s children.val
  offs := [8,40]
  refs := fun children answers length i bound ↦ references s children.val answers length i bound
  cap0 := fun children answers ↦ relabeled_cap s children.val answers
  inj := fun H injective left right answers answers' first second equal ↦
    relabeled_binding s H injective left right answers answers' first second equal

/-- Full adaptive child selection is supported with the actual chained-hash
seed description. No caller-supplied seed binding or reference hypothesis
remains. This is still the relabeled independent H/F compiler experiment. -/
theorem actual_seeds_adaptive_rom_soundness (s : Shape) (tensor keccak : List SparseEntry)
    (adversary : OracleComp KeccakCalls (Children s × Proof)) (QA : Nat) (hA : IsTotalQueryBound adversary QA)
    (QV : Nat) (hV : ∀ z, IsTotalQueryBound (verifierFam (seeds s) (PublicPrefix.program s tensor keccak) z) QV) :
    Pr{let result ← (romExperiment adversary (verifierFam (seeds s) (PublicPrefix.program s tensor keccak)))}[
      result.1.2 = true ∧ Wrong s tensor keccak result.1.1.1.val] ≤
        (QA+QV : Nat)*(errE 2+failBound (seeds s) (QA+QV)) :=
  adaptive_records_rom_soundness s tensor keccak (seeds s) (fun _ ↦ rfl) adversary QA hA QV hV

end RCSModel.Accumulator.FoldSeed
end
