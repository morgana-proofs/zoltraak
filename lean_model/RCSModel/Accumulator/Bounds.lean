module

public import RCSModel.Accumulator.Algebra
public import VCVio.OracleComp.Constructions.SampleableType.Measure

@[expose] public section
namespace RCSModel.Accumulator.Algebra

open OracleComp
open scoped ENNReal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [SampleableType F]

/-- Under a genuinely uniform independent scalar, an erroneous quadratic
sumcheck round is repaired with probability at most `2 / |F|`. -/
theorem quadratic_round_bad_probability_le
    (claimed honest : Polynomial F) (distinct : claimed ≠ honest)
    (claimedDegree : claimed.natDegree ≤ 2) (honestDegree : honest.natDegree ≤ 2) :
    Pr{let r ← $ᵗ F}[claimed.eval r = honest.eval r] ≤ 2 / (Fintype.card F : ENNReal) := by
  apply (SampleableType.prEvent_uniformSample_le_div_iff _).mpr
  exact round_bad_card_le claimed honest distinct claimedDegree honestDegree

/-- A nonzero input error is hidden by a uniform coefficient with probability at
most `1 / |F|`, for every fixed assignment of the other coefficients. -/
theorem cancelling_weight_probability_le (error rest : F) (nonzero : error ≠ 0) :
    Pr{let weight ← $ᵗ F}[weight * error + rest = 0] ≤ 1 / (Fintype.card F : ENNReal) := by
  have count : (Finset.univ.filter fun weight : F ↦ weight * error + rest = 0).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact unique_cancelling_weight nonzero (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  simpa using (SampleableType.prEvent_uniformSample_le_div_iff (c := 1)
    (fun weight : F ↦ weight * error + rest = 0)).mpr count

end RCSModel.Accumulator.Algebra
end
