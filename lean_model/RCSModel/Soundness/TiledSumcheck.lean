module

public import RCSModel.Soundness.AuthenticatedWitness
public import RCSModel.Accumulator.RomSpec
import LeanVM.Protocol.EndToEnd.Complete.BusFramework

/-! An individual-degree certificate for the summand in the tiled verifier. All endpoints
share one quadratic sumcheck on the packed bit table of the candidate word commitment. -/

@[expose] public section
namespace RCSModel.Soundness.Opening

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open RCSModel.Standalone (Tile LocalPoint View)
open RCSModel.Accumulator RCSModel.Accumulator.TensorSemantics RCSModel.Soundness.Tiling

theorem index_scale (pt : List E) (g a c : E) :
    indexMleFrom g pt (a*c) = a * indexMleFrom g pt c := by
  simp only [EndToEnd.Complete.indexMleFrom_eq,mul_assoc]

noncomputable def indexPolynomial (g acc : E) : List E → List E → Polynomial E
  | [], tail => Polynomial.C (acc * indexMleFrom (g^2) tail 1) *
      (1 + Polynomial.X * Polynomial.C (1+g))
  | x::xs, tail => indexPolynomial (g^2) (acc*(1+x*(1+g))) xs tail

theorem index_eval (bound tail : List E) (g acc x : E) :
    (indexPolynomial g acc bound tail).eval x = indexMleFrom g (bound++x::tail) acc := by
  induction bound generalizing g acc with
  | nil =>
    simp only [indexPolynomial,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,
      Polynomial.eval_one,Polynomial.eval_X,List.nil_append,indexMleFrom]
    rw [← mul_one (acc*(1+x*(1+g))),index_scale]
    ring
  | cons y ys ih => exact ih _ _

theorem index_degree (bound tail : List E) (g acc : E) :
    (indexPolynomial g acc bound tail).natDegree ≤ 1 := by
  induction bound generalizing g acc with
  | nil =>
    unfold indexPolynomial
    apply (Polynomial.natDegree_C_mul_le ..).trans
    apply (Polynomial.natDegree_add_le ..).trans
    exact max_le (by simp) ((Polynomial.natDegree_mul_C_le ..).trans (by simp))
  | cons y ys ih => exact ih _ _

noncomputable def index_affine : CoordinateAffine indexMle :=
  ⟨indexPolynomial gen 1,fun b t r ↦ index_eval b t gen 1 r,fun b t ↦ index_degree b t gen 1⟩

/-- Each coordinate in the tile is read by exactly one of the instance, local-column and
high-address equality factors. This also applies to shortened coordinate lists. -/
noncomputable def tile_affine (t : Tile) (s : Standalone.Layout) (r : LocalPoint) :
    CoordinateAffine (t.weight s r) := by
  let a := t.localBits.toNat
  let b := t.instanceBits.toNat
  let k := t.sourceOffset.toNat >>> (a+b)
  let hi := (CoordinateAffine.basis k).congr fun p ↦ (eqIndex_eq_basis p k).symm
  let inner := (CoordinateAffine.eqEval (r.a.take a)).concat hi a
  refine (((CoordinateAffine.eqEval (r.y.take b)).concat inner b).scale (localWeight t s r)).congr ?_
  intro p
  simp only [Standalone.Tile.weight,Standalone.suffix,localWeight,List.drop_drop,a,b,k,Nat.add_comm]
  ring

noncomputable def initial_affine (s : Standalone.Layout) (v : View) (r : LocalPoint) :
    CoordinateAffine (s.initial v r) :=
  CoordinateAffine.listSum _ _ (fun t ↦ tile_affine t s r)

noncomputable def weight_affine (s : Standalone.Layout) (r : LocalPoint) (extra : List WeightedEndpoint) :
    CoordinateAffine (weight s r extra) :=
  ((index_affine.concat (initial_affine s .word r) 6).add (initial_affine s .bit r)).add
    (CoordinateAffine.listSum extra (fun (q,_,w) p ↦ w * s.initial .bit q p)
      (fun (q,_,w) ↦ (initial_affine s .bit q).scale w))

/-- The polynomial on the dense address cube before the verifier has drawn its coordinates. -/
def witnessPolynomial (n : Nat) (w : Nat → UInt64) (p : List E) : E :=
  ∑ i ∈ Finset.range (2^(n+6)), eqIndex p i * bitEmbedding (denseBit w i)

noncomputable def witness_affine (n : Nat) (w : Nat → UInt64) :
    CoordinateAffine (witnessPolynomial n w) :=
  CoordinateAffine.finSum _ _ fun i ↦
    ((CoordinateAffine.basis i).scale (bitEmbedding (denseBit w i))).congr
      (fun p ↦ by rw [eqIndex_eq_basis,mul_comm])

def summand (s : Standalone.Layout) (r : LocalPoint) (extra : List WeightedEndpoint)
    (w : Nat → UInt64) (p : List E) : E :=
  weight s r extra p * witnessPolynomial s.header.wordBits.toNat w p

/-- A false batched tiling target remains a false terminal product except for the priced
quadratic sumcheck challenges. The certificate uses the standalone byte-program sumcheck. -/
noncomputable def tiledSumcheckSpec (s : Standalone.Layout) (r : LocalPoint) (value : E)
    (extra : List WeightedEndpoint) (w : Nat → UInt64) :
    let n := s.header.wordBits.toNat+6
    let f := summand s r extra w
    Spec (sumcheck (target value extra) 3 (List.replicate n none))
      (fun _ ↦ target value extra ≠ Cube.sum n f)
      (fun res _ ↦ res.1.length = n ∧ res.2 ≠ f res.1) (KeccakGkr.errE 2) 0 0 :=
  RomSpec.sumcheck_spec ((weight_affine s r extra).product (witness_affine _ w)).presentation _ _

theorem Closing.summand_eq {s r value ends ood} (c : Closing s r value ends ood)
    (q : Column s.stack) (matched : List.ofFn (packedSlice q (c.point.drop 6)) = c.slices) :
    c.result = summand s r c.extra (candidateWords q) c.point := by
  have n : (c.point.drop 6).length = s.header.wordBits.toNat := by simp [c.point_length]
  simpa only [summand,witnessPolynomial,denseEvaluation,n,List.take_append_drop] using
    c.product_check.trans (congrArg (weight s r c.extra c.point * ·) (c.authenticated_witness q matched))

end RCSModel.Soundness.Opening
end
