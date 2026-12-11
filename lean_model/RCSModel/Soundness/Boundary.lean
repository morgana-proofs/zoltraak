module

public import RCSModel.Soundness.Game
public import RCSModel.Soundness.Permutation
public import RCSModel.Extraction.NativeAgreement
public import RCSModel.Extraction.Pins
public import LeanVM.Protocol.Whir.Complete.Tables

/-! Connecting the field factors used in the transcript to the actual fixed-width PermCS messages. -/

@[expose] public section

namespace RCSModel.Soundness

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open RCSModel.R1CSKeccakPermCS Finset

def wordFactor {w} (gamma : Fin w → E) (beta : E) (m : Message w) : E :=
  beta + ∑ i, word_to_F128 (m i) * gamma i

theorem dot_eq_sum_left (l r : List E) :
    dot l r = ∑ i ∈ range l.length, l.getD i 0 * r.getD i 0 := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    cases r with
    | nil => simp
    | cons b r =>
      rw [Whir.Complete.dot_cons, ih, List.length_cons, sum_range_succ']
      simp only [List.getD_cons_succ,List.getD_cons_zero,add_comm]

theorem fingerprint_is_wordFactor {w} (gamma : Fin w → E) (beta : E) (tag addr : UInt64)
    (cell : List UInt64) :
    Standalone.fingerprint (List.ofFn gamma) beta tag addr cell =
      wordFactor gamma beta (paddedMessage w tag addr cell) := by
  unfold Standalone.fingerprint wordFactor
  congr 1
  rw [dot_eq_sum_left,List.length_ofFn,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [List.getD_eq_getElem _ 0 (by simpa using i.isLt), List.getElem_ofFn]
  let payload := tag :: addr :: cell
  have commute : (payload.map (fun x ↦ ofK (K.ofLane x))).getD i 0 = word_to_F128 (payload.getD i 0) := by
    by_cases hi : i.val < payload.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,word_to_F128]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_gt hi),
        Option.map_none, Option.getD_none]
      rfl
  rw [mul_comm]
  exact congrArg (· * gamma i) commute

/-- Both external product factors are evaluations of the abstract entry/RAM/ROM multisets.
In particular the receive side uses the final timestamp in the high 32 bits of each address. -/
theorem boundary_products {cfg : ProgramConfig} (l : Standalone.Layout)
    (gamma : Fin cfg.bus_words → E) (beta : E) :
    l.boundary (List.ofFn gamma) beta =
      let publicBus := boundary (cfg := cfg) l.key.entry l.statement l.header.finalTimes
      ((publicBus.publicSend.map (wordFactor gamma beta)).prod,
       (publicBus.publicReceive.map (wordFactor gamma beta)).prod) := by
  classical
  simp only [Standalone.Layout.boundary, boundary, fingerprint_is_wordFactor, prodE,
    ← List.prod_eq_foldl, Multiset.map_coe, Multiset.prod_coe, List.map_cons,
    List.map_append, List.map_map, Function.comp_def, List.prod_cons, List.prod_append, mul_assoc]

/-- The concrete game accepts the checked artifact and independent native key together. -/
noncomputable def applicationAdvantage {src keyText pin}
    (app : Extraction.PermCS.BoundApplication src pin)
    (native : Extraction.PermCS.NativeAgreement.BoundNative app.binding.parsed keyText)
    (adversary : OracleComp Common.RandomPermutationOracles Attempt) :=
  executionAdvantage app.binding.parsed.toConcrete native.key adversary

end RCSModel.Soundness
