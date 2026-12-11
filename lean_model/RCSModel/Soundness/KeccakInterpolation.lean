module

public import RCSModel.Soundness.KeccakTileSupport
public import RCSModel.Soundness.InstanceChannels

/-! Multilinear interpolation of committed endpoint reads along the variable
instance and wire axes with their fixed address bits held in place. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakEndpoints

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.Accumulator
open TensorSemantics Soundness.Opening Soundness.Tiling Polynomial

theorem affine_value {f : List E → E} (cert : CoordinateAffine f) (pre post : List E) (r : E) :
    f (pre++r::post) = (1+r)*f (pre++0::post)+r*f (pre++1::post) := by
  let q := cert.polynomial pre post
  have degree : q.natDegree ≤ 1 := cert.degree pre post
  rw [← cert.eval,← cert.eval,← cert.eval]
  change q.eval r = (1+r)*q.eval 0 + r*q.eval 1
  obtain ⟨a,b,h⟩ := exists_eq_X_add_C_of_natDegree_le_one degree
  rw [h]
  simp
  linear_combination -(r*b) * (CharTwo.two_eq_zero : (2:E) = 0)

theorem interpolate {f : List E → E} (cert : CoordinateAffine f) (pre point post : List E) :
    Cube.sum point.length (fun cube ↦ eqEval point cube * f (pre++cube++post)) =
      f (pre++point++post) := by
  induction point generalizing pre with
  | nil => simp [Cube.sum,eqEval]
  | cons r pt ih =>
    have one : (1:E)+r+1 = r := by linear_combination CharTwo.add_self_eq_zero (1:E)
    have go (bit : E) :
        Cube.sum pt.length (fun cube ↦ eqEval pt cube * f (pre++bit::cube++post)) =
          f (pre++bit::pt++post) := by
      simpa [List.append_assoc] using ih (pre++[bit])
    simp only [List.length_cons,Cube.sum,TensorSemantics.eqEval_cons,add_zero,one,mul_assoc]
    rw [cube_sum_scale,cube_sum_scale,go,go]
    simpa only [List.append_assoc,List.cons_append] using (affine_value cert pre (pt++post) r).symm

noncomputable def tileWireAffine (s : Standalone.Layout) (y z src : List E) (t : Tile) :
    CoordinateAffine (fun a ↦ t.weight s ⟨a,y,z⟩ src) := by
  let b := t.instanceBits.toNat
  let l := t.localBits.toNat
  let n := (s.statement.counts.getD t.component.toNat 0).toNat
  let first := (n >>> (b+1)) <<< (b+1)
  let fixed := ((src.drop b).take l)
  let scalar := eqIndex z t.component.toNat * suffix y b first *
    suffix src (l+b) t.sourceOffset.toNat * eqEval (y.take b) (src.take b)
  let split := (CoordinateAffine.eqEval fixed).concat (MatrixAction.affineIndex (t.localOffset.toNat >>> l)) l
  refine (split.scale scalar).congr ?_
  intro a
  simp only [Tile.weight,suffix,scalar,first,n,b,l,fixed]
  rw [LeanVM.Protocol.Whir.Complete.eqEval_comm ((src.drop _).take _) _]
  ring

noncomputable def wireAffine (s : Standalone.Layout) (w : Nat → UInt64) (y z : List E) :
    CoordinateAffine (fun a ↦ endpointRead s w ⟨a,y,z⟩) := by
  refine CoordinateAffine.finSum _ _ fun i ↦ ?_
  let src := booleanPoint (s.header.wordBits.toNat+6) i
  let initial : CoordinateAffine (fun a ↦ s.initial .bit ⟨a,y,z⟩ src) :=
    CoordinateAffine.listSum _ _ (tileWireAffine s y z src)
  exact (initial.scale (bitEmbedding (denseBit w i))).congr fun _ ↦ mul_comm _ _

noncomputable def instanceAffine (s : Standalone.Layout) (w : Nat → UInt64) (a z : List E) :
    CoordinateAffine (fun y ↦ endpointRead s w ⟨a,y,z⟩) := by
  refine CoordinateAffine.finSum _ _ fun i ↦ ?_
  let src := booleanPoint (s.header.wordBits.toNat+6) i
  let initial : CoordinateAffine (fun y ↦ s.initial .bit ⟨a,y,z⟩ src) :=
    CoordinateAffine.listSum _ _ (MatrixAction.tileInstanceAffine s a z src)
  exact (initial.scale (bitEmbedding (denseBit w i))).congr fun _ ↦ mul_comm _ _

end RCSModel.Soundness.KeccakEndpoints
end
