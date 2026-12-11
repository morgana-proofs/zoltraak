module

public import RCSModel.Soundness.BusSlot
public import RCSModel.Soundness.ProductLayer

/-! Both reported children must interpolate to the true send and receive channel. Once
either pair is wrong, one common fresh slot bit repairs it on at most one field element. -/
@[expose] public section
namespace RCSModel.Soundness.BusSlot

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier RCSModel.Standalone
open RCSModel.Soundness.MatrixAction
open Finset

def portIndex (right : Bool) : Fin 8 := if right then 7 else 6

def factor (s : Standalone.Layout) (w : Nat → UInt64) (beta : E) (g : GateResult)
    (right : Bool) (child : E) : E :=
  let out := g.withSlot (child::g.operands.slot)
  channelValue s w out (portIndex right) + slotCorrection s beta out right

theorem factor_line (s : Standalone.Layout) (w : Nat → UInt64) (beta : E) (g : GateResult) (right : Bool) :
    LinearOnSlot (factor s w beta g right) :=
  (channel_line s w g g.operands.slot _).add ((LinearOnSlot.const 1).add
    ((active_line s g.operands.slot g.instances g.components right).scale (1+beta)))

theorem line_roots {f g : E → E} (hf : LinearOnSlot f) (hg : LinearOnSlot g)
    (different : (f 0,f 1) ≠ (g 0,g 1)) :
    (univ.filter fun x ↦ f x = g x).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  have h1 := (hf x).symm.trans ((mem_filter.mp hx).2.trans (hg x))
  have h2 := (hf y).symm.trans ((mem_filter.mp hy).2.trans (hg y))
  have h : ((f 1-f 0)-(g 1-g 0))*(x-y) = 0 := by linear_combination h1-h2
  rcases mul_eq_zero.mp h with hs | hxy
  · have h0 : f 0 = g 0 := by linear_combination h1-x*hs
    have h1' : f 1 = g 1 := by linear_combination hs+h0
    exact (different (Prod.ext h0 h1')).elim
  · exact sub_eq_zero.mp hxy

theorem lerp_eq (a b x : E) : multilinearEval [a,b] [x] = a+x*(b-a) := by
  simp only [multilinearEval,List.foldl_cons,List.foldl_nil,foldPairs,List.headD_cons,CharTwo.sub_eq_add]
  ring

theorem lerp_line (a b : E) : LinearOnSlot (multilinearEval [a,b] [·]) := by
  intro x
  simp only [lerp_eq]
  ring

theorem child_roots {g : E → E} (hg : LinearOnSlot g) (left right : E)
    (wrong : [left,right] ≠ [g 0,g 1]) :
    (univ.filter fun x ↦ multilinearEval [left,right] [x] = g x).card ≤ 1 := by
  apply line_roots (lerp_line left right) hg
  intro agrees
  apply wrong
  simpa only [lerp_eq,zero_mul,add_zero,one_mul,add_sub_cancel] using
    (congrArg (fun pair : E × E ↦ [pair.1,pair.2]) agrees)

theorem nonport_slot {s : Standalone.Layout} (w : Nat → UInt64) (g : GateResult) (slot : List E)
    (c : Fin 8) (isGate : c.val < 6) :
    channelValue s w (g.withSlot slot) c = channelValue s w g c := by
  unfold channelValue
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  by_cases equal : e.channel = c
  · simp only [equal,ite_true]
    have row : rowCoefficient s.key (g.withSlot slot) e = rowCoefficient s.key g e := by
      simp only [rowCoefficient,GateResult.withSlot,equal,if_pos isGate]
    exact congrArg (· * entryRead s w g e) row
  · simp [equal]

theorem decoded_port {s : Standalone.Layout} (w : Nat → UInt64) (g : GateResult) (r : ChannelReads)
    (beta x : E) (l t : List E) (right : Bool) :
    let out := busChild s beta g r l t x
    out.2.ports.getD (if right then 1 else 0) 0 = channelValue s w out.1 (portIndex right) ↔
      multilinearEval (if right then t else l) [x] = factor s w beta g right x := by
  have cancel (a c b : E) : a+c=b ↔ a=b+c := by
    rw [← CharTwo.sub_eq_add b c,eq_sub_iff_add_eq]
  cases right <;> exact cancel _ _ _

end RCSModel.Soundness.BusSlot
end
