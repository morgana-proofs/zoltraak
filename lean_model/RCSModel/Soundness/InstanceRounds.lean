module

public import RCSModel.Soundness.InstanceChannels
public import RCSModel.Soundness.OrdinaryRows

/-! Honest instance-round polynomials for the native ABC residual and the two
bus products. The common instance challenge occurs once in each operand and
once in the equality weight, including on partially populated tiles. -/
@[expose] public section
namespace RCSModel.Soundness.GateTail

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.Accumulator
open RCSModel.Accumulator.TensorSemantics RCSModel.Soundness.MatrixAction
open RCSModel.Soundness.BusSlot Polynomial

structure InstanceCubic (f : List E → E) where
  polynomial : List E → List E → Polynomial E
  eval : ∀ pre tail x, (polynomial pre tail).eval x = f (pre ++ x :: tail)
  degree : ∀ pre tail, (polynomial pre tail).natDegree ≤ 3

noncomputable def weightedQuadratic {e f : List E → E} (a : CoordinateAffine e)
    (b : Cube.CoordinateQuadratic f) : InstanceCubic (fun y ↦ e y*f y) where
  polynomial pre tail := a.polynomial pre tail * b.polynomial pre tail
  eval pre tail x := by rw [Polynomial.eval_mul,a.eval,b.eval]
  degree pre tail := natDegree_mul_le.trans (Nat.add_le_add (a.degree pre tail) (b.degree pre tail))

noncomputable def nativeInstanceCubic (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult)
    (tau : LocalPoint) : InstanceCubic (fun y ↦ nativeValue s w {g with instances := y}
      (eqEval tau.a g.operands.native * eqEval tau.y y * eqEval tau.z g.components)) := by
  let h := channelInstanceAffine s w g
  let weight := (CoordinateAffine.eqEval tau.y).scale
    (eqEval tau.a g.operands.native * eqEval tau.z g.components)
  apply weightedQuadratic (weight.congr (fun y ↦ by ring))
  exact {
    polynomial := fun pre tail ↦ (h 0).polynomial pre tail * (h 1).polynomial pre tail + (h 2).polynomial pre tail
    eval := fun pre tail x ↦ by simp only [Polynomial.eval_add,Polynomial.eval_mul,(h 0).eval,(h 1).eval,(h 2).eval]
    degree := fun pre tail ↦ (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add ((h 0).degree pre tail) ((h 1).degree pre tail)))
      (((h 2).degree pre tail).trans (by decide))) }

noncomputable def activeInstanceAffine (s : Standalone.Layout) (slot z : List E) (right : Bool) :
    CoordinateAffine (fun y ↦ s.activeSlots slot y z right) := by
  refine CoordinateAffine.listSum _ _ fun ((c,n),i) ↦ ?_
  exact ((liveInstanceAffine n.toNat).scale (eqIndex z i *
    liveWeight slot (if right then c.receiveSlots else c.sendSlots))).congr (fun y ↦ by ring)

noncomputable def factorInstanceAffine (s : Standalone.Layout) (w : Nat → UInt64)
    (beta : E) (g : GateResult) (right : Bool) (child : E) :
    CoordinateAffine (fun y ↦ factor s w beta {g with instances := y} right child) :=
  let slot := child::g.operands.slot
  (channelInstanceAffine s w (g.withSlot slot) (portIndex right)).add
    ((CoordinateAffine.const 1).add ((activeInstanceAffine s slot g.components right).scale (1+beta)))

noncomputable def busInstanceCubic (s : Standalone.Layout) (w : Nat → UInt64)
    (f : Frontier) (g : GateResult) : InstanceCubic (fun y ↦ busValue s w f {g with instances := y}) := by
  let suffix := g.components ++ g.operands.slot
  let eq := CoordinateAffine.eqEval f.point
  have pref : CoordinateAffine (fun y ↦ eqEval (y++g.components++g.operands.slot) f.point) := {
    polynomial := fun pre tail ↦ eq.polynomial pre (tail++suffix)
    eval := fun pre tail x ↦ by rw [eq.eval,eqEval_comm f.point]; simp only [suffix,List.append_assoc,List.cons_append]
    degree := fun pre tail ↦ eq.degree pre (tail++suffix) }
  let prod (r : Bool) := (factorInstanceAffine s w f.beta g r 0).product (factorInstanceAffine s w f.beta g r 1)
  apply weightedQuadratic pref
  exact {
    polynomial := fun pre tail ↦ (prod false).polynomial pre tail + C f.mix * (prod true).polynomial pre tail
    eval := fun pre tail x ↦ by simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,(prod false).eval,(prod true).eval]
    degree := fun pre tail ↦ (natDegree_add_le _ _).trans (max_le ((prod false).degree pre tail)
      ((natDegree_C_mul_le _ _).trans ((prod true).degree pre tail))) }

/-- Extension of the sixteen sampled RMFE lane weights. On each actual
four-coordinate point it agrees with the verifier's table fold. -/
def laneWeight (mu point : List E) : E :=
  ∑ i ∈ Finset.range 16, mu.getD i 0 * eqEval (LeanVM.Protocol.EndToEnd.boolPoint 4 i) point

theorem laneWeight_eq {mu point : List E} (table : mu.length = 16) (low : point.length = 4) :
    laneWeight mu point = multilinearEval mu point :=
  (LeanVM.Protocol.Whir.Complete.multilinearEval_eq_sum 4 mu point table low).symm

noncomputable def mergedInstanceQuadratic (s : Standalone.Layout) (w : Nat → UInt64)
    (g : GateResult) (mu : List E) (a b c : E) :
    Cube.CoordinateQuadratic (fun low ↦ laneWeight mu low *
      dot [a,b,c] (let h := channelValue s w {g with instances := low++g.instances}
        [h 3,h 4,h 5])) := by
  have weight : CoordinateAffine (laneWeight mu) := CoordinateAffine.finSum _ _ fun i ↦
    (CoordinateAffine.eqEval _).scale (mu.getD i 0)
  let h (i : Fin 8) := channelInstanceAffine s w g i
  have along (i : Fin 8) : CoordinateAffine
      (fun low ↦ channelValue s w {g with instances := low ++ g.instances} i) := {
    polynomial := fun pre tail ↦ (h i).polynomial pre (tail++g.instances)
    eval := fun pre tail x ↦ by rw [(h i).eval]; simp only [List.append_assoc,List.cons_append]
    degree := fun pre tail ↦ (h i).degree pre (tail++g.instances) }
  apply weight.product
  refine ((((along 3).scale a).add ((along 4).scale b)).add ((along 5).scale c)).congr ?_
  intro low
  rw [ChannelBatch.dot_three]
  rfl

end RCSModel.Soundness.GateTail
end
