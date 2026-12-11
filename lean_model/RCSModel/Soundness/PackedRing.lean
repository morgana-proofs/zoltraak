module

public import RCSModel.Soundness.OpeningTrace
public import RCSModel.Soundness.RingSwitch
public import RCSModel.Accumulator.WeightSemantics
public import LeanVM.Protocol.EndToEnd.Front.RingFidelity
public import LeanVM.Protocol.EndToEnd.Front.RingMultilinear
import LeanVM.Protocol.EndToEnd.Front.LayoutArith
import LeanVM.Protocol.Whir.Complete.Tables

/-! The RCS ring switch uses the entire low-address prefix of one word commitment. The prefix
may have fewer than six address bits, including zero when the witness domain is a single word. -/

@[expose] public section
namespace RCSModel.Soundness.Opening

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.Ring (ringW frobPhi)
open RCSModel.Accumulator (eqIndex)

/-- The high-coordinate selector in `openTiled` selects the zero-address placement. -/
theorem high_selector (x : List E) (n : Nat) :
    (⟨n,0⟩ : Placement).eqAbove x = eqIndex (x.drop n) 0 := by
  rw [Placement.eqAbove,selectorPoint_eq_boolPoint,Whir.Complete.eqEval_comm,
    Accumulator.TensorSemantics.eqIndex_eq_eqAt,← eqEval_boolPoint_eqAt]
  simp [Nat.shiftRight_eq_div_pow]

theorem padded_weight (pt cs : List E) (target : E) :
    (paddedClaim pt target (fun x ↦ ringWeight pt x cs)).1 =
      fun x ↦ (⟨pt.length,0⟩ : Placement).eqAbove x * ringWeight pt (x.take pt.length) cs := by
  funext x
  rw [high_selector]
  exact mul_comm _ _

theorem padded_multilinear (μ : Nat) (pt cs : List E) (target : E) :
    IsMultilinearFn μ (paddedClaim pt target (fun x ↦ ringWeight pt x cs)).1 := by
  rw [padded_weight]
  exact isMultilinearFn_ringWeight _ _ _ _

/-- The actual bit slices of a candidate word column, at the verifier's sampled word point. -/
def packedSlice {μ : Nat} (q : Column μ) (pt : List E) (i : Fin 64) : E :=
  ∑ n ∈ Finset.range (2^pt.length), eqAt pt n * bitE ((qkAt 0 q n).toBitVec.getLsbD i)

private theorem packed_frob {μ : Nat} (q : Column μ) (pt : List E) (k : Nat) :
    ∑ n ∈ Finset.range (2^pt.length), eqAt (pt.map (· ^ 2^k)) n * ofK (qkAt 0 q n) =
      ∑ i : Fin 64, ringW i * packedSlice q pt i ^ 2^k := by
  simp only [packedSlice,ring_frob_sum,mul_pow,bitE_frob,eqAt_frob,ofK_eq_sum_bitE,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- All candidate words outside the live address cube have zero coefficient, regardless of
their values. This is also the pairing when the minimum WHIR domain adds high coordinates. -/
theorem holds_iff_packed {μ : Nat} (q : Column μ) (pt : List E) (fit : pt.length ≤ μ)
    (f g : Fin 8 → E) (target : E) :
    StackClaim.Holds μ (paddedClaim pt target
      (fun x ↦ ringWeight pt x (Ring.ringCoefficients (List.ofFn f) (List.ofFn g)))) q ↔
      target = ∑ i : Fin 64, ringW i * frobPhi 8 f g (packedSlice q pt i) := by
  unfold StackClaim.Holds
  rw [padded_weight]
  change (_ = target) ↔ _
  have fits : 0 + 2^pt.length ≤ 2^μ := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) fit
  simp only [ringWeight_eq_sum, Ring.length_ringCoefficients, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have term (k : Nat) :
      ∑ x : Fin (2^μ), (⟨pt.length,0⟩ : Placement).eqAbove (boolPoint μ x) *
        ((Ring.ringCoefficients (List.ofFn f) (List.ofFn g)).getD k 0 *
          eqEval (pt.map (· ^ 2^k)) ((boolPoint μ x).take pt.length)) * ofK (q.values.getD x 0) =
      (Ring.ringCoefficients (List.ofFn f) (List.ofFn g)).getD k 0 *
        ∑ i : Fin 64, ringW i * packedSlice q pt i ^ 2^k := by
    rw [← packed_frob,← sum_placed (dvd_zero _) fits _ (List.length_map ..) q, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [term]
  rw [eq_comm]
  apply Iff.of_eq
  apply congrArg (target = ·)
  simp only [Ring.frobPhi_eq_idxSum,Ring.idxSum_eq_sum_range,Ring.length_ringCoefficients,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The exceptional set in the pinned ring-switch theorem is exactly the event that this
verifier's padded claim holds for the committed candidate. -/
theorem holds_iff_ringBad {μ : Nat} (q : Column μ) (pt slices ch : List E)
    (fit : pt.length ≤ μ) (draws : ch.length = 16) :
    let r := mapResult pt slices ch
    StackClaim.Holds μ (paddedClaim pt r.1 r.2) q ↔ Ring.RingBad slices (packedSlice q pt) ch := by
  dsimp only [mapResult,ringMapWidth]
  rw [Ring.verifier_ringTarget,Ring.verifier_ringCoefficients,Ring.ringBad_iff draws,Ring.take_eq_ofFn_fOf draws,Ring.drop_eq_ofFn_gOf draws]
  exact holds_iff_packed _ _ fit _ _ _

open OracleComp in
/-- With unequal announced and true slices the false packed opening survives the sixteen
independent map draws with probability at most two divided by the field cardinality. -/
theorem false_packed_probability {μ : Nat} (q : Column μ) (pt : List E) (fit : pt.length ≤ μ)
    (slices : Fin 64 → E) (hne : slices ≠ packedSlice q pt) :
    Pr{let draws ← $ᵗ (Fin 16 → E)}[let r := mapResult pt (List.ofFn slices) (List.ofFn draws)
      StackClaim.Holds μ (paddedClaim pt r.1 r.2) q] ≤ 2 / (Fintype.card E : ENNReal) := by
  simpa only [holds_iff_ringBad _ _ _ _ fit List.length_ofFn] using
    falseSlices_probability_le slices (packedSlice q pt) hne

end RCSModel.Soundness.Opening
end
