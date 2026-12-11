module

public import RCSModel.Soundness.ScheduledChannels
public import RCSModel.Soundness.LowBatch
public import RCSModel.Soundness.ScheduledFamilies

/-! The three honest high-coordinate polynomials. RMFE sums native and bus
residuals over the sixteen low instances; Boolean operands are packed before
their product. On the ordinary path the low cube consists of a single point. -/
@[expose] public section
namespace RCSModel.Soundness.ScheduledChannels

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.Accumulator
open RCSModel.Accumulator.TensorSemantics RCSModel.Soundness.MatrixAction
open GateTail BusSlot LowRounds Polynomial

def lowBits (s : Standalone.Layout) := if s.key.rmfe then 4 else 0
def highBits (s : Standalone.Layout) := s.header.instanceBits.toNat-lowBits s

def weight (tau : LocalPoint) (g : GateResult) : E :=
  eqEval tau.a g.operands.native * eqEval tau.y g.instances * eqEval tau.z g.components

noncomputable def gateWeight (s : Standalone.Layout) (low : List E) (tau : LocalPoint) (gamma : List E) :
    CoordinateAffine (fun p ↦ weight tau (frame s (highBits s) low [] gamma p)) := by
  let inst := withPrefix (CoordinateAffine.eqEval tau.y) low
  refine (inst.concat ((CoordinateAffine.eqEval tau.z).concat (CoordinateAffine.eqEval tau.a)
    s.key.componentBits) (highBits s)).congr ?_
  intro p
  unfold weight frame
  ring

noncomputable def abcQuadratic {a b c : List E → E}
    (ha : CoordinateAffine a) (hb : CoordinateAffine b) (hc : CoordinateAffine c) (k : E) :
    Cube.CoordinateQuadratic (fun p ↦ a p * b p + k*c p) where
  polynomial u v := (ha.product hb).polynomial u v + (hc.scale k).polynomial u v
  eval u v x := by rw [Polynomial.eval_add,(ha.product hb).eval,(hc.scale k).eval]
  degree u v := (natDegree_add_le _ _).trans
    (max_le ((ha.product hb).degree u v) (((hc.scale k).degree u v).trans (by decide)))

noncomputable def nativeLane (s : Standalone.Layout) (w : Nat → UInt64) (gamma lane : List E) (tau : LocalPoint) :
    InstanceCubic (fun p ↦ let g := frame s (highBits s) lane [] gamma p
      nativeValue s w g (weight tau g)) := by
  let ch := channel s w (highBits s) lane [] gamma
  simpa only [nativeValue,one_mul] using weightedQuadratic (gateWeight s lane tau gamma)
    (abcQuadratic (ch 0) (ch 1) (ch 2) 1)

noncomputable def busLane (s : Standalone.Layout) (w : Nat → UInt64) (f : Frontier) (lane : List E) :
    InstanceCubic (fun p ↦ busValue s w f (frame s (highBits s) lane [] f.gamma p)) := by
  let G := frame s (highBits s) lane [] f.gamma
  have eqW : CoordinateAffine (fun p ↦ eqEval ((G p).instances++(G p).components++(G p).operands.slot) f.point) := by
    refine (withPrefix (CoordinateAffine.eqEval f.point) lane).congr ?_
    intro p
    rw [eqEval_comm]
    simp [G,frame,List.append_assoc,List.take_append_drop]
  let h := child s w (highBits s) lane f.gamma f.beta
  let A (side : Bool) := (h side 0).product (h side 1)
  exact weightedQuadratic eqW {
    polynomial u v := (A false).polynomial u v + C f.mix * (A true).polynomial u v
    eval u v x := by simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,(A false).eval,(A true).eval]
    degree u v := (natDegree_add_le _ _).trans (max_le ((A false).degree u v)
      ((natDegree_C_mul_le _ _).trans ((A true).degree u v))) }

noncomputable def sumCubic (n : Nat) (val : List E → List E → E) (each : ∀ lane, InstanceCubic (val lane)) :
    InstanceCubic (fun p ↦ Cube.sum n (fun lane ↦ val lane p)) := by
  induction n generalizing val with
  | zero => exact each []
  | succ n ih =>
    let a := ih (fun t ↦ val (0::t)) (fun t ↦ each (0::t))
    let b := ih (fun t ↦ val (1::t)) (fun t ↦ each (1::t))
    exact {
      polynomial u v := a.polynomial u v+b.polynomial u v
      eval u v x := by rw [Polynomial.eval_add,a.eval,b.eval]; rfl
      degree u v := (natDegree_add_le _ _).trans (max_le (a.degree u v) (b.degree u v)) }

noncomputable def sumAffine (n : Nat) (val : List E → List E → E) (each : ∀ lane, CoordinateAffine (val lane)) :
    CoordinateAffine (fun p ↦ Cube.sum n (fun lane ↦ val lane p)) := by
  induction n generalizing val with
  | zero => exact each []
  | succ n ih =>
    exact (ih (fun t ↦ val (0::t)) (fun t ↦ each (0::t))).add
      (ih (fun t ↦ val (1::t)) (fun t ↦ each (1::t)))

def operand (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (mu : List E) (ch : Fin 8) : E :=
  if s.key.rmfe then bitTotal s w g mu ch else channelValue s w g ch

noncomputable def bitOperand (s : Standalone.Layout) (w : Nat → UInt64) (mu gamma : List E) (ch : Fin 8) :
    CoordinateAffine (fun p ↦ operand s w (frame s (highBits s) [] [] gamma p) mu ch) := by
  unfold operand
  split
  · exact sumAffine 4 _ fun low ↦ (channel s w (highBits s) low [] gamma ch).scale (laneWeight mu low)
  · exact channel s w (highBits s) [] [] gamma ch

/-- High-coordinate family over the committed words, including arbitrary
partial instance batches and the true correction for padded bus slots. -/
noncomputable def family (s : Standalone.Layout) (w : Nat → UInt64) (tau q : LocalPoint)
    (f : Frontier) (mu : List E) (kappa : E) : Family :=
  let n := sumCubic (lowBits s) _ (fun l ↦ nativeLane s w f.gamma l tau)
  let bw := gateWeight s [] {q with y := q.y.drop (lowBits s)} f.gamma
  let ch := bitOperand s w mu f.gamma
  let b := weightedQuadratic bw (abcQuadratic (ch 3) (ch 4) (ch 5) kappa)
  let bus := sumCubic (lowBits s) _ (busLane s w f)
  { value := fun k ↦ match k with
      | .native => fun p ↦ Cube.sum (lowBits s) (fun l ↦ let g := frame s (highBits s) l [] f.gamma p
          nativeValue s w g (weight tau g))
      | .boolean => fun p ↦ let g := frame s (highBits s) [] [] f.gamma p
        weight {q with y := q.y.drop (lowBits s)} g *
          (operand s w g mu 3 * operand s w g mu 4 + kappa*operand s w g mu 5)
      | .bus => fun p ↦ Cube.sum (lowBits s) (fun l ↦ busValue s w f (frame s (highBits s) l [] f.gamma p))
    line := entry ⟨n.polynomial,b.polynomial,bus.polynomial⟩
    eval k := by cases k; exact n.eval; exact b.eval; exact bus.eval
    degree k := by cases k; exact n.degree; exact b.degree; exact bus.degree }

end RCSModel.Soundness.ScheduledChannels
end
