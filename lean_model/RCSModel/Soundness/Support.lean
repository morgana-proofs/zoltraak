module

public import RCSModel.Soundness.AffineSource
public import LeanVM.Protocol.EndToEnd.Front.BusPadding

/-! The two public activity weights count exactly the live instance and bus
slot at Boolean points, including at capacity and beyond the last component. -/

@[expose] public section
namespace RCSModel.Soundness

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier CompPoly CMlPolynomialEval
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Accumulator.TensorSemantics

theorem live_at {h : Nat} (x : Fin (2^h)) (count : Nat) (fits : count ≤ 2^h) :
    liveWeight (boolVec x : Vector E h).toList count = if x.val < count then 1 else 0 := by
  let p := (boolVec x : Vector E h).toList
  have full : p.take h = p := by simp [p]
  have round := EndToEnd.Front.padWeight_ofFn_take p count (m := h) (by simp [p]) fits
  rw [full] at round
  have vec : Vector.ofFn (fun i : Fin h ↦ p.getD i.val 0) = (boolVec x : Vector E h) := by
    apply Vector.ext
    intro i hi
    simp [p,List.getD_eq_getElem?_getD]
  rw [vec,Bus.padWeight,evalMle_boolVec] at round
  change 1 + paddingWeight p count = _
  rw [← round]
  simp only [Fin.getElem_fin,Vector.getElem_ofFn]
  by_cases active : x.val < count
  · simp [active,Nat.not_le.mpr active]
  · simp [active,Nat.le_of_not_gt active,CharTwo.add_self_eq_zero]

private theorem pick {α : Type} (list : List α) (f : α → E) (z : Fin (2^n))
    (bound : list.length ≤ 2^n) :
    (list.zipIdx.map fun (v,i) ↦ eqIndex (booleanPoint n z.val) i * f v).sum =
      (list[z.val]?.map f).getD 0 := by
  have tab : (list.zipIdx.map fun (v,i) ↦ eqIndex (booleanPoint n z.val) i * f v) =
      List.ofFn (fun j : Fin list.length ↦ eqIndex (booleanPoint n z.val) j.val * f list[j.val]) := by
    apply List.ext_getElem <;> simp
  rw [tab,List.sum_ofFn]
  simp_rw [eqIndex_booleanPoint n z.val _ z.isLt (lt_of_lt_of_le (Fin.isLt _) bound)]
  by_cases inside : z.val < list.length
  · let j : Fin list.length := ⟨z.val,inside⟩
    rw [Finset.sum_eq_single j]
    · simp [inside,j]
    · intro k _ ne
      have different : k.val ≠ z.val := fun eq ↦ ne (Fin.ext eq)
      simp [different]
    · simp
  · simp only [List.getElem?_eq_none (Nat.le_of_not_gt inside),Option.map_none,Option.getD_none]
    apply Finset.sum_eq_zero
    intro k _
    have ne : k.val ≠ z.val := fun eq ↦ inside (eq ▸ k.isLt)
    simp [ne]

theorem support_at (s : Standalone.Layout) (valid : s.valid = true) (key : s.key.admissible = true)
    (y : Fin (2^s.header.instanceBits.toNat)) (z : Fin (2^s.key.componentBits)) :
    s.support (boolVec y : Vector E _).toList (booleanPoint s.key.componentBits z.val) =
      if y.val < (s.statement.counts.getD z.val 0).toNat then 1 else 0 := by
  have v := valid
  simp only [Layout.valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at v
  have equal : s.statement.counts.length = s.key.components.length := by grind
  have bounded : ∀ x ∈ s.statement.counts, x.toNat ≤ 2^s.header.instanceBits.toNat := by grind
  have width : s.key.components.length ≤ 2^s.key.componentBits := by
    simp only [Key.admissible,Bool.and_eq_true,decide_eq_true_eq] at key
    exact key.1.1.1.1.1.1.1.1.1.1
  rw [Layout.support,sumE,← List.sum_eq_foldl,pick s.statement.counts (fun n ↦ liveWeight (boolVec y : Vector E _).toList n.toNat) z (equal ▸ width)]
  cases sel : s.statement.counts[z.val]? with
  | none => simp [List.getD_eq_getElem?_getD,sel]
  | some x =>
    have member := List.mem_of_getElem? sel
    simp [List.getD_eq_getElem?_getD,sel,live_at y x.toNat (bounded x member)]

/-- For every public send or receive slot, the affine correction is enabled
exactly on a live instance with a real slot in that direction. -/
theorem activeSlots_at (s : Standalone.Layout) (valid : s.valid = true) (key : s.key.admissible = true)
    (y : Fin (2^s.header.instanceBits.toNat)) (z : Fin (2^s.key.componentBits))
    (x : Fin (2^s.key.slotBits)) (receive : Bool) :
    let capacity := (s.key.components[z.val]?.map fun c ↦ if receive then c.receiveSlots else c.sendSlots).getD 0
    s.activeSlots (boolVec x : Vector E _).toList (boolVec y : Vector E _).toList
        (booleanPoint s.key.componentBits z.val) receive =
      if y.val < (s.statement.counts.getD z.val 0).toNat ∧ x.val < capacity then 1 else 0 := by
  dsimp only
  simp only [Layout.valid,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at valid
  have equal : s.statement.counts.length = s.key.components.length := by grind
  have counts : ∀ n ∈ s.statement.counts, n.toNat ≤ 2^s.header.instanceBits.toNat := by grind
  simp only [Key.admissible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at key
  have width : s.key.components.length ≤ 2^s.key.componentBits := key.1.1.1.1.1.1.1.1.1.1
  have bounds : ∀ c ∈ s.key.components, s.key.componentAdmissible c = true := by grind
  let pairs := s.key.components.zip s.statement.counts
  have fit : pairs.length ≤ 2^s.key.componentBits := by simpa [pairs,equal] using width
  unfold Layout.activeSlots
  rw [sumE,← List.sum_eq_foldl]
  simp_rw [mul_assoc]
  rw [pick pairs (fun v ↦ liveWeight (boolVec y : Vector E _).toList v.2.toNat *
    liveWeight (boolVec x : Vector E _).toList (if receive then v.1.receiveSlots else v.1.sendSlots)) z fit]
  by_cases hz : z.val < s.key.components.length
  · have hn : z.val < s.statement.counts.length := equal ▸ hz
    let c := s.key.components[z.val]
    have bc := bounds c (List.getElem_mem hz)
    simp only [Key.componentAdmissible,Bool.and_eq_true,decide_eq_true_eq] at bc
    have send := live_at x c.sendSlots bc.1.1.1
    have recv := live_at x c.receiveSlots bc.1.1.2
    have countBound := counts s.statement.counts[z.val] (List.getElem_mem hn)
    have inside : z.val < pairs.length := by simp [pairs,hz,hn]
    simp only [List.getElem?_eq_getElem inside,List.getElem?_eq_getElem hz,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hn,Option.map_some,Option.getD_some,pairs,List.getElem_zip,
      live_at y _ countBound]
    dsimp only [c] at *
    split_ifs <;> simp_all
  · have outOfPairs : pairs[z.val]? = none := List.getElem?_eq_none (by simp [pairs,equal]; omega)
    simp [outOfPairs,List.getElem?_eq_none (Nat.le_of_not_gt hz)]

end RCSModel.Soundness
