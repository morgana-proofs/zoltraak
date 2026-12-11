module

public import RCSModel.Soundness.TiledSumcheck

/-! The Boolean-cube target of the actual tiled sumcheck is the ordinary virtual witness
read plus one weighted bit-view read per exceptional endpoint, all on the same candidate. -/

@[expose] public section
namespace RCSModel.Soundness.Opening

open LeanVM.Parameters LeanVM.Protocol.Verifier
open RCSModel.Standalone (LocalPoint)
open RCSModel.Accumulator RCSModel.Accumulator.TensorSemantics RCSModel.Soundness.Tiling
open Finset

private theorem sum_cube_rows (bits : Nat) (rows : Finset Nat) (f : Nat → List E → E) :
    Cube.sum bits (fun p ↦ ∑ i ∈ rows, f i p) = ∑ i ∈ rows, Cube.sum bits (f i) := by
  induction rows using Finset.induction_on with
  | empty => simp
  | insert i rows hi ih =>
    simp only [Finset.sum_insert hi,cube_sum_add,ih]

/-- Applying a weight over the interpolated bit table equals reading the actual UInt64
candidate words at the cube vertices. This does not depend on the tile count or padding. -/
theorem dense_pairing (n : Nat) (w : Nat → UInt64) (f : List E → E) :
    Cube.sum (n+6) (fun p ↦ f p * witnessPolynomial n w p) =
      ∑ i ∈ range (2^(n+6)), f (booleanPoint (n+6) i) * bitEmbedding (denseBit w i) := by
  simp only [witnessPolynomial,Finset.mul_sum]
  rw [sum_cube_rows]
  apply sum_congr rfl
  intro i _
  let b := bitEmbedding (denseBit w i)
  have comm (p : List E) : f p * (eqIndex p i * b) = b * (f p * basis p i) := by
    rw [eqIndex_eq_basis]
    ring
  change Cube.sum (n+6) (fun p ↦ f p*(eqIndex p i*b)) = _
  simp_rw [comm]
  rw [cube_sum_scale,cube_basis_select,mul_comm]

def ordinaryRead (s : Standalone.Layout) (w : Nat → UInt64) (r : LocalPoint) : E :=
  let n := s.header.wordBits.toNat
  ∑ i ∈ range (2^(n+6)),
    let p := booleanPoint (n+6) i
    (indexMle (p.take 6) * s.initial .word r (p.drop 6) + s.initial .bit r p) *
      bitEmbedding (denseBit w i)

def endpointRead (s : Standalone.Layout) (w : Nat → UInt64) (r : LocalPoint) : E :=
  let n := s.header.wordBits.toNat
  ∑ i ∈ range (2^(n+6)), s.initial .bit r (booleanPoint (n+6) i) * bitEmbedding (denseBit w i)

theorem ordinaryRead_frame {s : Standalone.Layout} (valid : s.valid = true) (w : Nat → UInt64)
    (a y z : Nat) :
    ordinaryRead s w (cubeLocal s.key.inputBits s.header.instanceBits.toNat s.key.componentBits a y z) =
      R1CSKeccakPermCS.F64_to_F128 (localWord s w y z a) + bitEmbedding (localBit s w y z a) :=
  mixed_read valid w a y z

theorem endpointRead_frame {s : Standalone.Layout} (valid : s.valid = true) (w : Nat → UInt64)
    (a y z : Nat) :
    endpointRead s w (cubeLocal s.key.inputBits s.header.instanceBits.toNat s.key.componentBits a y z) =
      bitEmbedding (localBit s w y z a) := by
  rw [localBit_eq]
  exact dense_read valid .bit a y z _

/-- All endpoint coefficients in `openTiled` multiply their own virtual reads exactly once. -/
theorem tiled_target (s : Standalone.Layout) (w : Nat → UInt64) (r : LocalPoint)
    (extra : List WeightedEndpoint) :
    Cube.sum (s.header.wordBits.toNat+6) (summand s r extra w) =
      ordinaryRead s w r + sumE (extra.map fun (q,_,t) ↦ t * endpointRead s w q) := by
  unfold summand
  rw [dense_pairing]
  have sumList (xs : List E) : sumE xs = xs.sum := by simp only [sumE,← List.sum_eq_foldl]
  induction extra with
  | nil => simp [weight,sumList,ordinaryRead]
  | cons q rest ih =>
    rcases q with ⟨q,v,t⟩
    have add (p : List E) : weight s r ((q,v,t)::rest) p = weight s r rest p + t*s.initial .bit q p := by
      simp only [weight,List.map_cons,sumList,List.sum_cons]
      ring
    simp only [add,add_mul,Finset.sum_add_distrib,ih,List.map_cons,sumList,List.sum_cons]
    simp only [mul_assoc,← Finset.mul_sum,endpointRead]
    ring

end RCSModel.Soundness.Opening
end
