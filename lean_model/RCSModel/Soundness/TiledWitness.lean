module

public import RCSModel.Soundness.TileRead

/-! Reconstruction from an authenticated dense witness. At a component cube
point each tile contributes one physical table cell or zero. Multiple tiles
covering the same virtual address are added, as in the verifier. -/

@[expose] public section
namespace RCSModel.Soundness.Tiling

open LeanVM.Parameters LeanVM.Protocol.Verifier
open RCSModel.Standalone RCSModel.Accumulator.TensorSemantics Finset

def readTile {F : Type} [Zero F] (s : Standalone.Layout) (t : Tile) (n a y z : Nat) (w : Nat → F) : F :=
  let i := sourceAddress t a y
  if i < 2^n ∧ TileAddress t s s.key.inputBits s.header.instanceBits.toNat s.key.componentBits
      n a y z i then w i else 0

def readWitness {F : Type} [AddMonoid F] (s : Standalone.Layout) (v : View) (a y z : Nat)
    (w : Nat → F) : F :=
  ((s.header.tiles.filter (fun t ↦ t.view == v)).map fun t ↦
    readTile s t (sourceBits s v) a y z w).sum

theorem map_readWitness {F G : Type} [AddMonoid F] [AddMonoid G] (f : F →+ G)
    (s : Standalone.Layout) (v : View) (a y z : Nat) (w : Nat → F) :
    f (readWitness s v a y z w) = readWitness s v a y z (f ∘ w) := by
  simp only [readWitness,map_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply,readTile]
  split <;> simp

theorem dense_tile_read (s : Standalone.Layout) (t : Tile) (valid : t.valid s = true)
    (a y z : Nat) (w : Nat → E) :
    ∑ i ∈ range (2^(sourceBits s t.view)),
      t.weight s (cubeLocal s.key.inputBits s.header.instanceBits.toNat s.key.componentBits a y z)
        (booleanPoint (sourceBits s t.view) i) * w i =
      readTile s t (sourceBits s t.view) a y z w := by
  let n := sourceBits s t.view
  have dims := tile_dimensions valid
  have offset : t.sourceOffset.toNat < 2^n := by
    unfold Tile.valid at valid
    cases hit : s.key.components[t.component.toNat]? <;> simp [hit,aligned] at valid
    simp [n,sourceBits]
    grind
  have fit : t.localBits.toNat+t.instanceBits.toNat ≤ n := (Nat.add_comm _ _ ▸ dims.2.2)
  have weight (i : Nat) := weight_at_address t s s.key.inputBits s.header.instanceBits.toNat
    s.key.componentBits n a y z i dims.1 dims.2.1 fit
  change (∑ i ∈ range (2^n), t.weight s _ (booleanPoint n i) * w i) = _
  simp only [weight]
  let addr := sourceAddress t a y
  let covered i := TileAddress t s s.key.inputBits s.header.instanceBits.toNat s.key.componentBits n a y z i
  have uniq {i} (hi : i < 2^n) (h : covered i) : i = addr :=
    h.read hi offset fit
  change (∑ i ∈ range (2^n), (if covered i then 1 else 0)*w i) =
    if addr < 2^n ∧ covered addr then w addr else 0
  by_cases h : addr < 2^n ∧ covered addr
  · rw [if_pos h,sum_eq_single addr]
    · simp [h.2]
    · intro i hi ne
      have inactive : ¬ covered i := fun hit ↦ ne (uniq (mem_range.mp hi) hit)
      simp [inactive]
    · simp [h.1]
  · rw [if_neg h]
    apply sum_eq_zero
    intro i hi
    have inactive : ¬ covered i := by
      intro hit
      obtain rfl := uniq (mem_range.mp hi) hit
      exact h ⟨mem_range.mp hi,hit⟩
    simp [inactive]

private theorem sum_tiles {ι : Type} (indices : Finset Nat) (tiles : List ι)
    (f : Nat → ι → E) (w : Nat → E) :
    ∑ i ∈ indices, (tiles.map (f i)).sum * w i =
      (tiles.map fun t ↦ ∑ i ∈ indices, f i t * w i).sum := by
  induction tiles with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib,ih]

/-- Applying the verifier's entire bit-view or word-view selector to a dense
table reconstructs the frame value, including overlap and zero extension. -/
theorem dense_read {s : Standalone.Layout} (ok : s.valid = true) (v : View) (a y z : Nat)
    (w : Nat → E) :
    ∑ i ∈ range (2^sourceBits s v),
      s.initial v (cubeLocal s.key.inputBits s.header.instanceBits.toNat s.key.componentBits a y z)
        (booleanPoint (sourceBits s v) i) * w i = readWitness s v a y z w := by
  simp only [Layout.initial, sumE, ← List.sum_eq_foldl, readWitness]
  rw [sum_tiles]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t mem
  obtain ⟨ht,hv⟩ := List.mem_filter.mp mem
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 t ht
  have same : t.view = v := beq_iff_eq.mp hv
  subst v
  exact dense_tile_read s t valid a y z w

/-- Every actual frame coordinate has just one interpretation, even if a
proof guesses a noncanonical placement. Coordinates beyond the last live
instance are zero for both views. -/
theorem readWitness_zero {F : Type} [AddMonoid F] {s : Standalone.Layout}
    (ok : s.valid = true) (keyOk : s.key.admissible = true) (v : View) (a y z : Nat)
    (w : Nat → F) (c : Component) (component : s.key.components[z]? = some c)
    (ha : a < 2^s.key.inputBits) (hy : y < 2^s.header.instanceBits.toNat)
    (hz : z < 2^s.key.componentBits)
    (skip : c.viewAt a ≠ v ∨ (s.statement.counts.getD z 0).toNat ≤ y) :
    readWitness s v a y z w = 0 := by
  have tileOk := (Bool.and_eq_true_iff.mp ok).2
  have allCounts : ∀ n ∈ s.statement.counts, n.toNat ≤ 2^s.header.instanceBits.toNat := by
    simp only [Layout.valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
    exact ok.1.1.1.1.1.1.2
  have sameLength : s.statement.counts.length = s.key.components.length := by
    simp only [Layout.valid,Bool.and_eq_true,beq_iff_eq] at ok
    exact ok.1.1.1.1.1.1.1.2
  have bound : z < s.statement.counts.length := sameLength ▸ (List.getElem?_eq_some_iff.mp component).1
  have below := allCounts s.statement.counts[z] (List.getElem_mem bound)
  rw [← List.getD_eq_getElem _ _ bound] at below
  unfold readWitness
  apply List.sum_eq_zero
  intro x mem
  obtain ⟨t,member,rfl⟩ := List.mem_map.mp mem
  obtain ⟨tmem,view⟩ := List.mem_filter.mp member
  have valid := List.all_eq_true.mp tileOk t tmem
  simp only [readTile]
  split
  · rename_i h
    obtain ⟨id,found,hfound,type⟩ := h.2.typed valid keyOk ha hz
    have same : found = c := Option.some.inj (hfound.symm.trans component)
    subst found
    have live := h.2.instance_live valid (tile_dimensions valid).2.1 hy (id ▸ below)
    rw [id] at live
    exact False.elim (skip.elim (fun wrong ↦ wrong (type.trans (beq_iff_eq.mp view))) (by omega))
  · rfl

end RCSModel.Soundness.Tiling
