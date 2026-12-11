module

public import RCSModel.Soundness.KeccakInterpolation
public import RCSModel.Accumulator.CubeEnumeration

/-! Evaluation of the deployed Keccak endpoint query. The low instance bits,
half selector and low wire bits interpolate the same tiled candidate words. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakEndpoints

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.Accumulator
open TensorSemantics Soundness.Opening

private def addressTag (ending : Bool) (h : E) : List E :=
  if ending then [0,h] else [1+h,0]

private def fixedRead (s : Standalone.Layout) (words : Nat → UInt64)
    (z wirePad instPad inst wire : List E) (half : E) (ending : Bool) :=
  endpointRead s words ⟨wire++(addressTag ending half++wirePad),inst++instPad,z⟩

private theorem tag_affine {f : List E → E} (cert : CoordinateAffine f)
    (wire ap : List E) (h : E) (ending : Bool) :
    f (wire++(addressTag ending h++ap)) =
      (1+h)*f (wire++(addressTag ending 0++ap)) + h*f (wire++(addressTag ending 1++ap)) := by
  have two : (1:E)+1=0 := CharTwo.add_self_eq_zero 1
  have cancels : 1+(1+h)=h := by rw [← add_assoc,two,zero_add]
  cases ending with
  | false =>
    change f (wire ++ (1+h)::0::ap) = (1+h)*f (wire ++ (1+0)::0::ap)+h*f (wire ++ (1+1)::0::ap)
    have eqn := affine_value cert wire (0::ap) (1+h)
    rw [cancels] at eqn
    rw [add_zero,two,add_comm ((1+h)*_)]
    exact eqn
  | true =>
    change f (wire ++ 0::h::ap) = (1+h)*f (wire ++ 0::0::ap)+h*f (wire ++ 0::1::ap)
    have eqn := affine_value cert (wire++[(0:E)]) ap h
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using eqn

private theorem fixed_half (s : Standalone.Layout) (words : Nat → UInt64)
    (z ap yp inst wire : List E) (h : E) (ending : Bool) :
    fixedRead s words z ap yp inst wire h ending =
      (1+h)*fixedRead s words z ap yp inst wire 0 ending +
      h*fixedRead s words z ap yp inst wire 1 ending :=
  tag_affine (wireAffine s words (inst++yp) z) wire ap h ending

private theorem fixed_interpolate (s : Standalone.Layout) (words : Nat → UInt64)
    (z ap yp inst wire : List E) (h : E) (ending : Bool) :
    fixedRead s words z ap yp inst wire h ending =
      Cube.sum inst.length (fun y ↦ eqEval inst y * Cube.sum wire.length (fun a ↦ eqEval wire a *
        ((1+h)*fixedRead s words z ap yp y a 0 ending + h*fixedRead s words z ap yp y a 1 ending))) := by
  let read (y a : List E) := fixedRead s words z ap yp y a h ending
  have iy : Cube.sum inst.length (fun y ↦ eqEval inst y * read y wire) = read inst wire := by
    simpa [read,fixedRead] using interpolate
      (instanceAffine s words (wire++(addressTag ending h++ap)) z) [] inst yp
  rw [← show read inst wire = fixedRead s words z ap yp inst wire h ending from rfl,← iy]
  apply cube_sum_congr
  intro y _
  apply congrArg (eqEval inst y * ·)
  have ia : Cube.sum wire.length (fun a ↦ eqEval wire a * read y a) = read y wire := by
    simpa [read,fixedRead,List.append_assoc] using interpolate
      (wireAffine s words (y++yp) z) [] wire (addressTag ending h++ap)
  rw [← ia]
  exact cube_sum_congr _ _ _ fun a _ ↦ congrArg (eqEval wire a * ·) (fixed_half _ _ _ _ _ _ _ _ _)

private theorem fixed_at (s : Standalone.Layout) (words : Nat → UInt64) (id : Nat)
    (inst wire : List E) (half : E) (ending : Bool) :
    fixedRead s words (selectorPoint id s.key.componentBits)
      (List.replicate (s.key.inputBits-(wire.length+2)) 0)
      (List.replicate (s.header.instanceBits.toNat-inst.length) 0) inst wire half ending =
      endpointRead s words (statePoint s id inst wire half ending) := by
  cases ending <;> simp [fixedRead,statePoint,addressTag,List.append_assoc]

/-- Exact equality for arbitrary extension-field coordinates. The same
statement covers the input/midpoint and midpoint/output endpoint queries. -/
theorem endpoint_interpolate (s : Standalone.Layout) (words : Nat → UInt64) (id : Nat)
    (inst wire : List E) (half : E) (ending : Bool) :
    endpointRead s words (statePoint s id inst wire half ending) =
      Cube.sum inst.length (fun y ↦ eqEval inst y * Cube.sum wire.length (fun a ↦ eqEval wire a *
        ((1+half)*endpointRead s words (statePoint s id y a 0 ending) +
          half*endpointRead s words (statePoint s id y a 1 ending)))) := by
  rw [← fixed_at,fixed_interpolate]
  apply cube_sum_congr
  intro y hy
  apply congrArg (eqEval inst y * ·)
  apply cube_sum_congr
  intro a ha
  simp only [← ha,← hy,fixed_at]

/-- The evaluated witness of a real endpoint at the Boolean pair of indices.
Three data blocks suffice for both half choices. -/
def endpointBit (s : Standalone.Layout) (words : Nat → UInt64) (id : Nat) (ending half : Bool)
    (y a : Nat) : E :=
  if a < 1600 ∧ y < (s.statement.counts.getD id 0).toNat then
    LeanVM.Protocol.KeccakGkr.bitE (LeanVM.Protocol.KeccakGkr.sbit (state s words id y (region ending half)) a)
  else 0

theorem read_as_lanes {s : Standalone.Layout} (valid : s.valid = true)
    (keyOk : s.key.admissible = true) (words : Nat → UInt64) {id : Nat} {c : Component}
    (comp : s.key.components[id]? = some c) (keccak : c.keccak = true)
    (inst wire : List E) (half : E) (ending : Bool) (width : wire.length = 11)
    (keyWidth : 13 ≤ s.key.inputBits) (instWidth : inst.length ≤ s.header.instanceBits.toNat)
    (idInside : id < 2^s.key.componentBits) :
    endpointRead s words (statePoint s id inst wire half ending) =
      ∑ y ∈ Finset.range (2^inst.length), eqIndex inst y *
        ∑ a ∈ Finset.range 2048, eqIndex wire a *
          ((1+half)*endpointBit s words id ending false y a + half*endpointBit s words id ending true y a) := by
  rw [endpoint_interpolate,Cube.sum_indices]
  apply Finset.sum_congr rfl
  intro y hy
  rw [eqEval_booleanPoint,Cube.sum_indices,width]
  apply congrArg (eqIndex inst y * ·)
  apply Finset.sum_congr rfl
  intro a ha
  have basis := eqEval_booleanPoint wire a
  rw [width] at basis
  have read (b : Bool) := read_full_cube valid keyOk words comp keccak y inst.length a ending b
    (Finset.mem_range.mp ha) (Finset.mem_range.mp hy) keyWidth instWidth idInside
  have atZero := read false
  have atOne := read true
  simp only [LeanVM.Protocol.KeccakGkr.bitE_false] at atZero
  simp only [LeanVM.Protocol.KeccakGkr.bitE_true] at atOne
  rw [basis,atZero,atOne]
  rfl

end RCSModel.Soundness.KeccakEndpoints
end
