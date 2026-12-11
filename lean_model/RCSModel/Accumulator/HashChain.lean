module

public import RCSModel.Accumulator.FoldSeedRefs

/-! Binding of the actual hash chain under injective answers. Seed/link domain
tags exclude changing the number of records while retaining a chain digest. -/
@[expose] public section
namespace RCSModel.Accumulator.FoldSeed

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.KeccakHash

theorem words_length (data : List UInt64) : (words data).length = 8*data.length := by
  induction data with
  | nil => rfl
  | cons x xs ih => simp only [words,List.flatMap_cons,List.length_append,wordBytes_length,List.length_cons] at ih ⊢; omega

theorem words_injective : Function.Injective words := by
  intro left right equal
  have lengths := congrArg List.length equal
  rw [words_length,words_length] at lengths
  exact flatMap_inj_of_length wordBytes_length wordBytes_injective (by omega) equal

theorem first_word (word : UInt64) (tail : List UInt64) : (words (word::tail)).take 8 = wordBytes word := by
  unfold words
  rw [List.flatMap_cons,← wordBytes_length word,List.take_left]

theorem seed_link_disjoint (s : Shape) (count : Nat) (previous encoded : Digest256) :
    seedData s count ≠ linkData previous encoded := by
  intro equal
  have first := congrArg (List.take 8) equal
  change (words (foldSeed::(s.programId.toList++[count.toUInt64]))).take 8 =
    (words (foldLink::(previous.toList++encoded.toList))).take 8 at first
  rw [first_word,first_word] at first
  have tag := wordBytes_injective first
  exact (by decide : foldSeed ≠ foldLink) tag

theorem linkData_inj {a b c d : Digest256} (equal : linkData a b = linkData c d) : a = c ∧ b = d := by
  constructor
  · apply digestBytes_injective
    simpa only [chunk_link_previous] using congrArg (chunkAt 8) equal
  · apply digestBytes_injective
    simpa only [chunk_link_record] using congrArg (chunkAt 40) equal

theorem seedData_count (s : Shape) (left right : Nat) (equal : seedData s left = seedData s right) :
    left.toUInt64 = right.toUInt64 := by
  have serialized := words_injective equal
  change ([foldSeed]++s.programId.toList++[left.toUInt64]) =
    ([foldSeed]++s.programId.toList++[right.toUInt64]) at serialized
  have tail := List.append_cancel_left serialized
  simpa only [List.cons.injEq,and_true] using tail

inductive Chain (H : Bytes → Option Digest256) (s : Shape) : Nat → List Record → Digest256 → Prop
  | initial (count : Nat) (digest : Digest256) (answer : H (seedData s count) = some digest) : Chain H s count [] digest
  | link {count : Nat} {records : List Record} {previous : Digest256}
      (chain : Chain H s count records previous) (record : Record) (encoded next : Digest256)
      (recordAnswer : H (recordData record) = some encoded)
      (linkAnswer : H (linkData previous encoded) = some next) :
      Chain H s count (records++[record]) next

/-- Equality of terminal chain digests fixes the count word and all encoded
records, including the chain length. No collision-resistance axiom is used. -/
theorem Chain.binding {H : Bytes → Option Digest256} {s : Shape} (injective : AnswersInj H)
    {leftCount rightCount : Nat} {left right : List Record} {digest : Digest256}
    (first : Chain H s leftCount left digest) (second : Chain H s rightCount right digest) :
    leftCount.toUInt64 = rightCount.toUInt64 ∧ left.map recordData = right.map recordData := by
  induction first generalizing rightCount right with
  | initial digest answer =>
    cases second with
    | initial _ otherAnswer =>
      exact ⟨seedData_count s leftCount rightCount (injective _ _ _ answer otherAnswer),rfl⟩
    | @link records previous chain record encoded next recordAnswer linkAnswer =>
      exact False.elim (seed_link_disjoint s leftCount previous encoded (injective _ _ _ answer linkAnswer))
  | @link records previous chain record encoded next recordAnswer linkAnswer ih =>
    cases second with
    | initial _ otherAnswer =>
      exact False.elim (seed_link_disjoint s rightCount previous encoded (injective _ _ _ otherAnswer linkAnswer))
    | @link records' previous' chain' record' encoded' next' recordAnswer' linkAnswer' =>
      have linkEqual := linkData_inj (injective _ _ _ linkAnswer linkAnswer')
      rw [← linkEqual.2] at recordAnswer'
      have recordEqual : recordData record = recordData record' := injective _ _ _ recordAnswer recordAnswer'
      rw [← linkEqual.1] at chain'
      have prior := ih chain'
      exact ⟨prior.1,by simp only [List.map_append,List.map_cons,List.map_nil,prior.2,recordEqual]⟩

theorem hashSteps_record (s : Shape) (children : List FoldChild) (r : Nat)
    (bound : r < (children.flatMap FoldChild.records).length) :
    (relabeled s children).hs[2*r+1]? = some (fun _ ↦ recordData (children.flatMap FoldChild.records)[r]) := by
  have aux : ∀ (records : List Record) (r : Nat) (bound : r < records.length),
      (steps records)[2*r]? = some (fun _ ↦ recordData records[r]) := by
    intro records
    induction records with
    | nil => intro r bound; simp at bound
    | cons record records ih =>
      intro r bound
      cases r with
      | zero => simp [steps]
      | succ r =>
        have shifted : 2*(r+1) = 2*r+2 := by omega
        rw [shifted]
        simpa only [steps,List.flatMap_cons,List.cons_append,List.nil_append,List.getElem?_cons_succ,List.getElem_cons_succ] using
          ih r (by simp only [List.length_cons] at bound; omega)
  simpa only [relabeled,native,List.getElem?_cons_succ] using aux (children.flatMap FoldChild.records) r bound

/-- Answered native seed steps form exactly the record/link chain. -/
theorem answered_chain (H : Bytes → Option Digest256) (s : Shape) (children : List FoldChild)
    (answers : List Digest256) (answered : Answered H (relabeled s children) answers) :
    Chain H s children.length (children.flatMap FoldChild.records) (answers.getLastD default) := by
  let records := children.flatMap FoldChild.records
  have length : answers.length = 1+2*records.length := answered.1.trans (hashSteps_length s children)
  have getEq (i : Nat) (hi : i < answers.length) : answers.getD i default = answers[i] := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  have prefixChain : ∀ r, r ≤ records.length → Chain H s children.length (records.take r)
      (answers.getD (2*r) default) := by
    intro r
    induction r with
    | zero =>
      intro _
      obtain ⟨f,field,response⟩ := answered.2 0 (by omega)
      have field' : f = fun _ ↦ seedData s children.length := by
        simpa only [relabeled,native,List.getElem?_cons_zero,Option.some.injEq] using field.symm
      rw [field'] at response
      exact .initial _ _ (by simpa only [Nat.mul_zero,getEq 0 (by omega)] using response)
    | succ r ih =>
      intro bound
      have live : r < records.length := by omega
      obtain ⟨f,field,response⟩ := answered.2 (2*r+1) (by omega)
      rw [hashSteps_record s children r live] at field
      have fvalue := Option.some.inj field
      subst f
      obtain ⟨g,gfield,linkResponse⟩ := answered.2 (2*r+2) (by omega)
      rw [hashSteps_link s children r live] at gfield
      have gvalue := Option.some.inj gfield
      subst g
      have taken : (answers.take (2*r+2)).length = 2*r+2 := by simp only [List.length_take]; omega
      have gets (i : Nat) (hi : i < 2*r+2) : (answers.take (2*r+2)).getD i default = answers.getD i default := by
        simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,ite_true]
      unfold linkInput at linkResponse
      rw [taken,show 2*r+2-2 = 2*r by omega,show 2*r+2-1 = 2*r+1 by omega,gets _ (by omega),gets _ (by omega)] at linkResponse
      rw [getEq _ (by omega),getEq _ (by omega)] at linkResponse
      have previousChain := ih (by omega)
      rw [getEq (2*r) (by omega)] at previousChain
      have chain := Chain.link previousChain records[r] answers[2*r+1] answers[2*r+2] response linkResponse
      rw [List.take_succ_eq_append_getElem live,show 2*(r+1) = 2*r+2 by omega,getEq (2*r+2) (by omega)]
      exact chain
  have complete := prefixChain records.length le_rfl
  rw [List.take_length] at complete
  have final : answers.getD (2*records.length) default = answers.getLastD default := by
    simp only [List.getD_eq_getElem?_getD,List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,length]
    congr 2
    omega
  rwa [final] at complete

end RCSModel.Accumulator.FoldSeed
end
