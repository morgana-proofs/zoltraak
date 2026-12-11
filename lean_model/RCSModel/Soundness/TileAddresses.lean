module

public import RCSModel.Soundness.Tiling
public import RCSModel.Accumulator.WeightsAtCube

/-! The verifier's tile weight at Boolean addresses is the indicator of the
address permutation: the instance bits go first in the packed source address. -/

@[expose] public section
namespace RCSModel.Soundness.Tiling

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Accumulator.TensorSemantics

abbrev matchesBits (n address pattern : Nat) : Prop := address % 2^n = pattern % 2^n

private theorem eqIndexAt (n address pattern : Nat) :
    eqIndex (booleanPoint n address) pattern = if matchesBits n address pattern then 1 else 0 := by
  rw [← booleanPoint_mod n address, eqIndex_eq_eqAt, eqAt_mod, booleanPoint_length,
    ← eqIndex_eq_eqAt, eqIndex_booleanPoint _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.mod_lt _ (Nat.two_pow_pos _))]
  simp only [matchesBits, eq_comm]

private theorem eqEvalAt (n x y : Nat) :
    eqEval (booleanPoint n x) (booleanPoint n y) = if matchesBits n x y then 1 else 0 := by
  have h := eqEval_booleanPoint (booleanPoint n x) y
  rw [booleanPoint_length] at h
  rw [h,eqIndexAt]

private theorem suffixAt (n free addr start : Nat) (h : free ≤ n) :
    suffix (booleanPoint n addr) free start =
      if matchesBits (n-free) (addr / 2^free) (start / 2^free) then 1 else 0 := by
  rw [suffix,booleanPoint_drop _ _ _ h,eqIndexAt,Nat.shiftRight_eq_div_pow]

def cubeLocal (na ny nz a y z : Nat) : LocalPoint :=
  ⟨booleanPoint na a, booleanPoint ny y, booleanPoint nz z⟩

/-- The three suffix checks select a patch. The two low-bit comparisons specify
which local column and instance it copies at a given packed address. -/
def TileAddress (t : Tile) (s : Standalone.Layout) (na ny nz ns a y z src : Nat) : Prop :=
  let i := t.component.toNat
  let l := t.localBits.toNat
  let b := t.instanceBits.toNat
  let first := (((s.statement.counts.getD i 0).toNat >>> (b+1)) <<< (b+1))
  matchesBits nz z i ∧ matchesBits (na-l) (a/2^l) (t.localOffset.toNat/2^l) ∧
    matchesBits (ny-b) (y/2^b) (first/2^b) ∧
    matchesBits (ns-(l+b)) (src/2^(l+b)) (t.sourceOffset.toNat/2^(l+b)) ∧
    matchesBits b y src ∧ matchesBits l a (src/2^b)

instance (t : Tile) (s : Standalone.Layout) (na ny nz ns a y z src : Nat) :
    Decidable (TileAddress t s na ny nz ns a y z src) := by unfold TileAddress; infer_instance

theorem weight_at_address (t : Tile) (s : Standalone.Layout) (na ny nz ns a y z src : Nat)
    (ha : t.localBits.toNat ≤ na) (hy : t.instanceBits.toNat ≤ ny)
    (hs : t.localBits.toNat+t.instanceBits.toNat ≤ ns) :
    t.weight s (cubeLocal na ny nz a y z) (booleanPoint ns src) =
      if TileAddress t s na ny nz ns a y z src then 1 else 0 := by
  simp only [Tile.weight,cubeLocal,eqIndexAt,suffixAt _ _ _ _ ha,suffixAt _ _ _ _ hy,
    suffixAt _ _ _ _ hs,booleanPoint_take _ _ _ hy, booleanPoint_take _ _ _ ha,
    booleanPoint_take ns _ _ (show t.instanceBits.toNat ≤ ns by omega),
    booleanPoint_drop ns _ _ (show t.instanceBits.toNat ≤ ns by omega),
    booleanPoint_take (ns-t.instanceBits.toNat) _ _ (by omega : t.localBits.toNat ≤ _),
    eqEvalAt,TileAddress]
  split_ifs <;> simp_all

end RCSModel.Soundness.Tiling
