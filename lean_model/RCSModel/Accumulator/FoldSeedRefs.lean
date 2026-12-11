module

public import RCSModel.Accumulator.FoldSeed
public import LeanVM.Protocol.KeccakHash

/-! Every hash answer in the actual fold chain is referenced by a later link
at byte offset 8/40, or by the final digest view after input relabeling. -/
@[expose] public section
namespace RCSModel.Accumulator.FoldSeed

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.KeccakHash

theorem steps_length (records : List Record) : (steps records).length = 2*records.length := by
  induction records with
  | nil => rfl
  | cons record records ih => simp only [steps,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at ih ⊢; omega

theorem steps_link (records : List Record) (r : Nat) (bound : r < records.length) :
    (steps records)[2*r+1]? = some linkInput := by
  induction records generalizing r with
  | nil => simp at bound
  | cons record records ih =>
    cases r with
    | zero => simp [steps]
    | succ r =>
      have index : 2*(r+1)+1 = (2*r+1)+2 := by omega
      rw [index]
      simpa only [steps,List.flatMap_cons,List.cons_append,List.nil_append,List.getElem?_cons_succ] using
        ih r (by simp only [List.length_cons] at bound; omega)

theorem hashSteps_length (s : Shape) (children : List FoldChild) :
    (relabeled s children).hs.length = 1+2*(children.flatMap FoldChild.records).length := by
  simp only [relabeled,native,List.length_cons,steps_length]
  omega

theorem hashSteps_link (s : Shape) (children : List FoldChild) (r : Nat)
    (bound : r < (children.flatMap FoldChild.records).length) :
    (relabeled s children).hs[2*r+2]? = some linkInput := by
  simpa only [relabeled,native,List.getElem?_cons_succ] using steps_link (children.flatMap FoldChild.records) r bound

theorem chunk_link_previous (previous encoded : Digest256) : chunkAt 8 (linkData previous encoded) = digestBytes previous := by
  have encodedInput : linkData previous encoded = wordBytes foldLink ++ digestBytes previous ++ digestBytes encoded := by
    simp [linkData,words,digestBytes,List.append_assoc]
  rw [encodedInput]
  have empty : (wordBytes foldLink).drop 8 = [] := List.drop_eq_nil_of_le (by rw [wordBytes_length])
  simp [chunkAt,List.drop_append,wordBytes_length,digestBytes_length,empty]

theorem chunk_link_record (previous encoded : Digest256) : chunkAt 40 (linkData previous encoded) = digestBytes encoded := by
  have encodedInput : linkData previous encoded = wordBytes foldLink ++ digestBytes previous ++ digestBytes encoded := by
    simp [linkData,words,digestBytes,List.append_assoc]
  rw [encodedInput]
  have length : (wordBytes foldLink++digestBytes previous).length = 40 := by simp [wordBytes_length,digestBytes_length]
  rw [chunkAt,← length,List.drop_left]
  rw [← digestBytes_length encoded,List.take_length]

private theorem getD_take {α : Type} (list : List α) (count index : Nat) (default : α) (bound : index < count) :
    (list.take count).getD index default = list.getD index default := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,bound,ite_true]

/-- The pinned reference law, now satisfied by the actual hash-chain steps.
There are exactly two referenced hash-input offsets independent of batch size. -/
theorem references (s : Shape) (children : List FoldChild) (answers : List Digest256)
    (length : answers.length = (relabeled s children).hs.length) (i : Nat) (bound : i < answers.length) :
    laneDigest ((relabeled s children).fin answers) = answers[i] ∨
      ∃ j f, i < j ∧ (relabeled s children).hs[j]? = some f ∧
        ∃ o ∈ ([8,40] : List Nat), chunkAt o (f (answers.take j)) = digestBytes answers[i] := by
  have size := length.trans (hashSteps_length s children)
  let records := children.flatMap FoldChild.records
  change answers.length = 1+2*records.length at size
  by_cases last : i = 2*records.length
  · left
    rw [relabeled_fin,laneDigest_seedInput]
    have index : answers.length-1 = i := by omega
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_getElem?,index,List.getElem?_eq_getElem bound,Option.getD_some]
  · right
    let r := i/2
    have inrange : r < records.length := by omega
    let j := 2*r+2
    have next : i < j := by omega
    have nextLive : j < answers.length := by omega
    refine ⟨j,linkInput,next,hashSteps_link s children r inrange,?_⟩
    have taken : (answers.take j).length = j := List.length_take.trans (Nat.min_eq_left (Nat.le_of_lt nextLive))
    rcases Nat.mod_two_eq_zero_or_one i with even | odd
    · refine ⟨8,by simp,?_⟩
      unfold linkInput
      rw [chunk_link_previous,taken,show j-2 = i by omega,getD_take _ j i default next]
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,Option.getD_some]
    · refine ⟨40,by simp,?_⟩
      unfold linkInput
      rw [chunk_link_record,taken,show j-1 = i by omega,getD_take _ j i default next]
      simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bound,Option.getD_some]

end RCSModel.Accumulator.FoldSeed
end
