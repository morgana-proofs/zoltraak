module

public import RCSModel.Standalone.Opening
public import LeanVM.Protocol.RingVerifier
public import LeanVM.Protocol.Field
public import VCVio.OracleComp.Constructions.SampleableType.Measure

/-! The slice-opening reduction calls precisely the pinned ring verifier. For a fixed false
64-slice claim this instantiates its exceptional-set theorem in VCVio's uniform-point experiment. -/

@[expose] public section

namespace RCSModel.Soundness

open LeanVM.Parameters LeanVM.Protocol.Ring OracleComp
open scoped ENNReal

open Classical in
theorem falseSlices_probability_le (s z : Fin 64 → E) (h : s ≠ z) :
    Pr{let v ← $ᵗ (Fin 16 → E)}[RingBad (List.ofFn s) z (List.ofFn v)] ≤
      2 / (Fintype.card E : ℝ≥0∞) := by
  rw [SampleableType.prEvent_uniformSample]
  rw [Fintype.card_fun, Fintype.card_fin]
  have ratio := ringBad_ratio_le h
  rw [Finset.sum_boole] at ratio
  simpa [div_eq_mul_inv, mul_comm, ENNReal.inv_pow] using ratio

end RCSModel.Soundness
