module

public import RCSModel.Soundness.TiledOpening
public import RCSModel.Soundness.AffineSource

/-! The witness factor of the preceding universal matrix contraction. The free coordinates
are an affine-constant selector, a wire index and a component index. Instances are already
fixed at the gate argument's challenge. -/

@[expose] public section
namespace RCSModel.Soundness.MatrixAction

open LeanVM.Parameters LeanVM.Protocol.Verifier
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Accumulator.TensorSemantics
open RCSModel.Soundness.Opening RCSModel.Soundness.Tiling
open Finset

noncomputable def affineIndex (j : Nat) : CoordinateAffine (fun p ↦ eqIndex p j) :=
  (CoordinateAffine.basis j).congr fun _ ↦ (eqIndex_eq_basis _ _).symm

def contractionPoint (x : Nat) (y p : List E) : LocalPoint := ⟨p.take x, y, p.drop x⟩

/-- Each tile is separately multilinear in the contraction coordinates. The bit and
word views can overlap in the dense address domain without increasing the degree. -/
noncomputable def localTileAffine (s : Standalone.Layout) (y source : List E) (t : Tile) :
    CoordinateAffine (fun p ↦ t.weight s (contractionPoint s.key.inputBits y p) source) := by
  let a := t.localBits.toNat
  let b := t.instanceBits.toNat
  let c := t.component.toNat
  let n := (s.statement.counts.getD c 0).toNat
  let scalar := suffix y b ((n >>> (b+1)) <<< (b+1)) * suffix source (a+b) t.sourceOffset.toNat *
    eqEval (y.take b) (source.take b)
  let wire := (CoordinateAffine.eqEval ((source.drop b).take a)).concat
    (affineIndex (t.localOffset.toNat >>> a)) a
  refine ((wire.concat (affineIndex c) s.key.inputBits).scale scalar).congr ?_
  intro p
  simp only [Tile.weight,contractionPoint,suffix,a,b,c,n,scalar]
  rw [eqEval_comm ((source.drop _).take _) _]
  ring

noncomputable def localInitialAffine (s : Standalone.Layout) (v : View) (y source : List E) :
    CoordinateAffine (fun p ↦ s.initial v (contractionPoint s.key.inputBits y p) source) :=
  CoordinateAffine.listSum _ _ (localTileAffine s y source)

/-- The actual virtual scalar authenticated by tiling is multilinear in wire and component.
The statement holds for every proposed dense witness and every instance challenge. -/
noncomputable def virtualReadAffine (s : Standalone.Layout) (words : Nat → UInt64) (y : List E) :
    CoordinateAffine (fun p ↦ ordinaryRead s words (contractionPoint s.key.inputBits y p)) := by
  refine CoordinateAffine.finSum _ _ fun i ↦ ?_
  let u := booleanPoint (s.header.wordBits.toNat+6) i
  let bit := bitEmbedding (denseBit words i)
  refine ((((localInitialAffine s .word y (u.drop 6)).scale (indexMle (u.take 6))).add
    (localInitialAffine s .bit y u)).scale bit).congr ?_
  intro p
  exact mul_comm _ _

noncomputable def supportAffine (s : Standalone.Layout) (y : List E) :
    CoordinateAffine (s.support y) :=
  CoordinateAffine.listSum _ _ fun (n,c) ↦ ((affineIndex c).scale (liveWeight y n.toNat)).congr
    fun _ ↦ mul_comm _ _

/-- The first source coordinate switches between the authenticated virtual witness and
the activity-gated affine constant at ordinary wire address zero. -/
def augmentedRead (s : Standalone.Layout) (words : Nat → UInt64) (y p : List E) : E :=
  let a := p.headD 0
  let lp := contractionPoint s.key.inputBits y (p.drop 1)
  (1+a)*ordinaryRead s words lp + a*eqIndex lp.a 0*s.support y lp.z

noncomputable def augmentedReadAffine (s : Standalone.Layout) (words : Nat → UInt64) (y : List E) :
    CoordinateAffine (augmentedRead s words y) := by
  let live := (affineIndex 0).concat (supportAffine s y) s.key.inputBits
  refine (((CoordinateAffine.head 1 1).concat (virtualReadAffine s words y) 1).add
    ((CoordinateAffine.head 0 1).concat live 1)).congr ?_
  intro p
  cases p <;> simp [augmentedRead,contractionPoint,mul_assoc]

end RCSModel.Soundness.MatrixAction
end
