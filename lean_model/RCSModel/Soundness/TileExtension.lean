module

public import RCSModel.Soundness.TileAddresses
public import LeanVM.Protocol.Whir.Complete.Tables

/-! Each tile pulls the dense table back along one copy map. The verifier's
closed form extends that same map to every challenge in the source cube. -/

@[expose] public section
namespace RCSModel.Soundness.Tiling

open LeanVM.Parameters LeanVM.Protocol.Verifier
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Accumulator.TensorSemantics
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir

def packedPoint (t : Tile) (p : LocalPoint) (sourceBits : Nat) : List E :=
  let b := t.instanceBits.toNat
  let a := t.localBits.toNat
  p.y.take b ++ (p.a.take a ++ booleanPoint (sourceBits-(b+a)) (t.sourceOffset.toNat >>> (b+a)))

def localWeight (t : Tile) (s : Standalone.Layout) (p : LocalPoint) : E :=
  let b := t.instanceBits.toNat
  let id := t.component.toNat
  let n := (s.statement.counts.getD id 0).toNat
  eqIndex p.z id * suffix p.a t.localBits.toNat t.localOffset.toNat *
    suffix p.y b ((n >>> (b+1)) <<< (b+1))

theorem packedPoint_length {t : Tile} {p : LocalPoint} {n : Nat}
    (ha : t.localBits.toNat ≤ p.a.length) (hb : t.instanceBits.toNat ≤ p.y.length)
    (hn : t.instanceBits.toNat+t.localBits.toNat ≤ n) : (packedPoint t p n).length = n := by
  simp [packedPoint,List.length_take, Nat.min_eq_left ha, Nat.min_eq_left hb]
  omega

private theorem splitEq (l r x : List E) (h : l.length ≤ x.length) :
    eqEval (l++r) x = eqEval l (x.take l.length) * eqEval r (x.drop l.length) := by
  convert Complete.eqEval_append l r (x.take l.length) (x.drop l.length)
    (by simp [List.length_take, Nat.min_eq_left h]) using 1
  rw [List.take_append_drop]

theorem weight_eq_kernel (t : Tile) (s : Standalone.Layout) (p : LocalPoint) (src : List E)
    (ha : t.localBits.toNat ≤ p.a.length) (hb : t.instanceBits.toNat ≤ p.y.length)
    (hs : t.instanceBits.toNat+t.localBits.toNat ≤ src.length) :
    t.weight s p src = localWeight t s p * eqEval (packedPoint t p src.length) src := by
  have ya : (p.y.take t.instanceBits.toNat).length = t.instanceBits.toNat := by simp [hb]
  have xa : (p.a.take t.localBits.toNat).length = t.localBits.toNat := by simp [ha]
  unfold packedPoint
  rw [splitEq _ _ src (by rw [ya]; omega),ya,splitEq _ _ (src.drop _) (by
    rw [xa,List.length_drop]; omega),xa,List.drop_drop]
  have tail := eqEval_booleanPoint (src.drop (t.instanceBits.toNat+t.localBits.toNat))
    (t.sourceOffset.toNat >>> (t.instanceBits.toNat+t.localBits.toNat))
  rw [List.length_drop] at tail
  rw [Complete.eqEval_comm (booleanPoint _ _), tail]
  simp only [Tile.weight,localWeight,suffix]
  rw [Nat.add_comm t.localBits.toNat t.instanceBits.toNat]
  ring

theorem source_multilinear (t : Tile) (s : Standalone.Layout) (p : LocalPoint) (n : Nat)
    (ha : t.localBits.toNat ≤ p.a.length) (hb : t.instanceBits.toNat ≤ p.y.length)
    (hs : t.instanceBits.toNat+t.localBits.toNat ≤ n) :
    IsMultilinearFn n (t.weight s p) := by
  have h := Complete.isMultilinearFn_eqEval (packedPoint t p n)
  rw [packedPoint_length ha hb hs] at h
  apply Complete.isMultilinearFn_congr (Complete.isMultilinearFn_const_mul h (localWeight t s p))
  intro src length
  simpa only [length] using (weight_eq_kernel t s p src ha hb (length ▸ hs)).symm

def sourceBits (s : Standalone.Layout) (v : View) : Nat :=
  s.header.wordBits.toNat + if v == .bit then 6 else 0

theorem tile_dimensions {s : Standalone.Layout} {t : Tile} (ok : t.valid s = true) :
    t.localBits.toNat ≤ s.key.inputBits ∧ t.instanceBits.toNat ≤ s.header.instanceBits.toNat ∧
      t.instanceBits.toNat+t.localBits.toNat ≤ sourceBits s t.view := by
  unfold Tile.valid at ok
  cases hit : s.key.components[t.component.toNat]? <;> simp [hit,aligned] at ok
  exact ⟨by grind, by grind, by simp [sourceBits]; omega⟩

/-- The entire tiled matrix at a local point is multilinear in the dense
source address. This holds even if a proof-supplied header uses overlapping tiles. -/
theorem initial_multilinear {s : Standalone.Layout} (ok : s.valid = true) (v : View) (p : LocalPoint)
    (ha : p.a.length = s.key.inputBits) (hy : p.y.length = s.header.instanceBits.toNat) :
    IsMultilinearFn (sourceBits s v) (s.initial v p) := by
  set tiles := s.header.tiles.filter fun t ↦ t.view == v
  have allOk : s.header.tiles.all (·.valid s) = true := (Bool.and_eq_true_iff.mp ok).2
  have each (t : Tile) (mem : t ∈ tiles) : IsMultilinearFn (sourceBits s v) (t.weight s p) := by
    obtain ⟨member,view⟩ := List.mem_filter.mp mem
    have dims := tile_dimensions (List.all_eq_true.mp allOk t member)
    apply source_multilinear
    · simpa [ha] using dims.1
    · simpa [hy] using dims.2.1
    · simpa [beq_iff_eq.mp view] using dims.2.2
  have h := Complete.isMultilinearFn_list_sum tiles (fun _ ↦ 1) (fun t ↦ t.weight s p) each
  apply Complete.isMultilinearFn_congr h
  intro src _
  simp [Standalone.Layout.initial,tiles,sumE,←List.sum_eq_foldl]

/-- The selector used by the actual opening equals interpolation of the table
that counts covering tiles in the field. No assumption on the witness is needed. -/
theorem initial_eq_table {s : Standalone.Layout} (ok : s.valid = true) (v : View) (p : LocalPoint)
    (ha : p.a.length = s.key.inputBits) (hy : p.y.length = s.header.instanceBits.toNat)
    (src : List E) (hlen : src.length = sourceBits s v) :
    multilinearEval (Complete.tableOf (sourceBits s v) (s.initial v p)) src = s.initial v p src :=
  Complete.multilinearEval_tableOf (initial_multilinear ok v p ha hy) src hlen

end RCSModel.Soundness.Tiling
