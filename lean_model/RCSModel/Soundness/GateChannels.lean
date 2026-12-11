module

public import RCSModel.Soundness.ContractionTarget

/-! The eight scalars batched at the end of the gate argument. Each honest scalar is a
sparse channel of the actual native matrix applied to the same authenticated frame. -/
@[expose] public section
namespace RCSModel.Soundness.MatrixAction

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.Accumulator

/-- `channel` is A, B, C, their three Boolean counterparts, L or R, in key order.
No channel-batching scalar is used to compute any of these eight values. -/
def channelValue (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (channel : Fin 8) : E :=
  (s.key.allEntries.map fun e ↦ if e.channel = channel then
    rowCoefficient s.key g e * entryRead s w g e else 0).sum

private theorem regroup (entries : List Entry) (value : Entry → E) (scale : Fin 8 → E) :
    (entries.map fun e ↦ scale e.channel * value e).sum =
      ∑ c : Fin 8, scale c * (entries.map fun e ↦ if e.channel = c then value e else 0).sum := by
  induction entries with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero]
    simp [ih]

/-- The target of the universal contraction is exactly the one linear combination of the
eight honest channels using the coefficients returned by `Standalone.gates`. -/
theorem channel_target {s : Standalone.Layout} (valid : s.key.admissible = true)
    (w : Nat → UInt64) (g : GateResult) :
    Cube.sum (1+s.key.inputBits+s.key.componentBits) (contractionTerm s w g) =
      ∑ c : Fin 8, g.operands.scales.getD c.val 0 * channelValue s w g c := by
  rw [sparse_target valid,sumE,← List.sum_eq_foldl]
  unfold channelValue
  rw [← regroup]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  simp only [fixedCoefficient]
  ring

/-- Caller-facing form of the gate precondition. The eight ordinary scalars and all
exceptional endpoints refer to the same dense words. -/
theorem gateDisagrees_iff {s : Standalone.Layout} (valid : s.key.admissible = true)
    (w : Nat → UInt64) (g : GateResult) :
    gateDisagrees s w g ↔
      g.target ≠ ∑ c : Fin 8, g.operands.scales.getD c.val 0 * channelValue s w g c ∨
        ∃ i, Opening.endpointError s w g.endpoints i ≠ 0 := by
  rw [gateDisagrees,channel_target valid]

end RCSModel.Soundness.MatrixAction
end
