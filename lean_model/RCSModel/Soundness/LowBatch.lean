module

public import RCSModel.Soundness.LowOpening

/-! The three low-coordinate Boolean operands claimed by the RMFE prover
are fixed before the three independent batching scalars are drawn. -/
@[expose] public section
namespace RCSModel.Soundness.LowRounds

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier RCSModel.Standalone
open RCSModel.Accumulator RCSModel.Accumulator.TensorSemantics RCSModel.Soundness.MatrixAction
open RCSModel.Soundness.ChannelBatch OracleComp
open scoped ENNReal

def bitTotal (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult)
    (mu : List E) (channel : Fin 8) : E :=
  Cube.sum 4 (fun low ↦ GateTail.laneWeight mu low * channelValue s w {g with instances := low++g.instances} channel)

theorem mixedSum (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (tau : LocalPoint)
    (f : Frontier) (mu : List E) (a b c : E) :
    (operands s w g tau f mu a b c).sum 4 [] .boolean =
      a*bitTotal s w g mu 3 + b*bitTotal s w g mu 4 + c*bitTotal s w g mu 5 := by
  let h := fun (i : Fin 8) (low : List E) ↦ channelValue s w {g with instances := low++g.instances} i
  let weight := GateTail.laneWeight mu
  let scaled := fun i low ↦ weight low * h i low
  change Cube.sum 4 (fun low ↦ weight low * dot [a,b,c] [h 3 low,h 4 low,h 5 low]) = _
  have expand (low : List E) : weight low * dot [a,b,c] [h 3 low,h 4 low,h 5 low] =
      a*scaled 3 low + b*scaled 4 low + c*scaled 5 low := by
    rw [ChannelBatch.dot_three]
    change weight low * (a*h 3 low+b*h 4 low+c*h 5 low) =
      a*(weight low*h 3 low)+b*(weight low*h 4 low)+c*(weight low*h 5 low)
    ring
  simp only [expand,cube_sum_add,cube_sum_scale]
  rfl

def otherFit (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (tau : LocalPoint)
    (f : Frontier) (mu : List E) (n p : E) : Prop :=
  let F := operands s w g tau f mu 0 0 0
  n=F.sum 4 [] .native ∧ p=F.sum 4 [] .bus ∧ endpointsOK s w g

def wrongStart (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (tau : LocalPoint)
    (f : Frontier) (mu : List E) (n b p eq k : E) : Prop :=
  ¬otherFit s w g tau f mu n p ∨ b ≠ eq*(bitTotal s w g mu 3 * bitTotal s w g mu 4 + k*bitTotal s w g mu 5)

def checkedStart (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (tau : LocalPoint)
    (f : Frontier) (mu : List E) (n p : E) (bit : List E) (xs : List E) : Prop :=
  Alive (fun _ : Unit ↦ operands s w g tau f mu (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0))
    (fun _ ↦ endpointsOK s w g) 4 [] ⟨n,dot xs bit,p⟩ ()

theorem fixed_sum (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (tau : LocalPoint)
    (f : Frontier) (mu : List E) (a b c : E) (n : Nat) (pre : List E) (k : Kind) (fixed : k ≠ .boolean) :
    (operands s w g tau f mu a b c).sum n pre k = (operands s w g tau f mu 0 0 0).sum n pre k := by
  unfold Family.sum
  apply congrArg (Cube.sum n)
  funext point
  cases k with
  | native | bus => simp only [operands,ofOperands,entry]
  | boolean => exact (fixed rfl).elim

theorem ofFn_three (xs : Fin 3 → E) : List.ofFn xs = [xs 0,xs 1,xs 2] := rfl

open Classical in
theorem scale_escape (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (tau : LocalPoint)
    (f : Frontier) (mu : List E) (n v p eq k : E) (x y z : E)
    (bad : wrongStart s w g tau f mu n v p eq k) (abc : v=eq*(x*y+k*z)) :
    Pr{let xs ← $ᵗ (Fin 3 → E)}[checkedStart s w g tau f mu n p [x,y,z] (List.ofFn xs)] ≤
      1/(Fintype.card E : ℝ≥0∞) := by
  let T := bitTotal s w g mu
  by_cases fit : otherFit s w g tau f mu n p
  · have different := bad.resolve_left (not_not_intro fit)
    let error := fun i : Fin 3 ↦ [x-T 3,y-T 4,z-T 5].getD i.val 0
    have nz : ∃ i, error i ≠ 0 := by
      by_contra! zero
      have hx : x = T 3 := sub_eq_zero.mp (zero 0)
      have hy : y = T 4 := sub_eq_zero.mp (zero 1)
      have hz : z = T 5 := sub_eq_zero.mp (zero 2)
      exact different (by simpa only [hx,hy,hz,T] using abc)
    refine (prEvent_mono _ _ (fun xs ↦ Batching.linear error xs = 0) fun xs ok ↦ ?_).trans
      (Batching.collision_probability_le _ _ nz)
    rw [ofFn_three] at ok
    have result := ok.1 Kind.boolean
    change dot [xs 0,xs 1,xs 2] [x,y,z] = (operands s w g tau f mu (xs 0) (xs 1) (xs 2)).sum 4 [] .boolean at result
    rw [mixedSum,ChannelBatch.dot_three] at result
    change xs 0*x+xs 1*y+xs 2*z = xs 0*T 3+xs 1*T 4+xs 2*T 5 at result
    simp only [Batching.linear,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change xs 0*(x-T 3)+(xs 1*(y-T 4)+xs 2*(z-T 5))=0
    linear_combination result
  · have impossible (xs : Fin 3 → E) : ¬checkedStart s w g tau f mu n p [x,y,z] (List.ofFn xs) := by
      intro ok
      rw [ofFn_three] at ok
      apply fit
      refine ⟨(ok.1 .native).trans ?_,(ok.1 .bus).trans ?_,ok.2⟩
      · exact fixed_sum s w g tau f mu (xs 0) (xs 1) (xs 2) 4 [] .native (by decide)
      · exact fixed_sum s w g tau f mu (xs 0) (xs 1) (xs 2) 4 [] .bus (by decide)
    simp only [impossible,prEvent_false]
    exact zero_le

end RCSModel.Soundness.LowRounds
end
