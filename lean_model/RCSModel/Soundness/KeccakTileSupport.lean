module

public import RCSModel.Soundness.KeccakEndpoints

/-! Support of the committed Keccak endpoint tables at all Boolean addresses,
including the 448 unused wires of each state and inactive instances. -/

@[expose] public section
namespace RCSModel.Soundness.KeccakEndpoints

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open RCSModel.Standalone RCSModel.Accumulator.TensorSemantics RCSModel.Soundness.Tiling

private theorem tile_keccak_region {s : Standalone.Layout} {t : Tile} {c : Component}
    (valid : t.valid s = true) (component : s.key.components[t.component.toNat]? = some c)
    (keccak : c.keccak = true) :
    ∃ start ∈ [0,2048,4096], start ≤ t.localOffset.toNat ∧
      t.localOffset.toNat+2^t.localBits.toNat ≤ start+1600 := by
  have within : [0,2048,4096].any (fun start : Nat ↦ start ≤ t.localOffset.toNat &&
      t.localOffset.toNat+2^t.localBits.toNat ≤ start+1600) = true := by
    simp [Tile.valid,component,keccak] at valid ⊢
    grind
  simpa only [List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] using within

theorem localBit_unused {s : Standalone.Layout} (valid : s.valid = true)
    (keyOk : s.key.admissible = true) (words : Nat → UInt64) {id : Nat} {c : Component}
    (comp : s.key.components[id]? = some c) (keccak : c.keccak = true)
    (y wire : Nat) (ending half : Bool) (unused : 1600 ≤ wire) (fits : wire < 2048)
    (wireWidth : 13 ≤ s.key.inputBits) (idInside : id < 2^s.key.componentBits) :
    localBit s words y id (wire+2048*region ending half) = 0 := by
  let addr := wire+2048*region ending half
  have rb : region ending half ≤ 2 := by cases ending <;> cases half <;> decide
  have bound : addr < 2^s.key.inputBits := lt_of_lt_of_le (by dsimp [addr]; omega : addr < 2^13)
    (Nat.pow_le_pow_right (by decide) wireWidth)
  have tileOk := (Bool.and_eq_true_iff.mp valid).2
  unfold localBit readWitness
  apply List.sum_eq_zero
  intro entry mem
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
  have good := List.all_eq_true.mp tileOk t (List.mem_filter.mp ht).1
  simp only [readTile]
  split
  · rename_i h
    have same := (h.2.typed good keyOk bound idInside).1
    have interval := h.2.local_bounds good rfl bound
    obtain ⟨start,member,first,last⟩ :=
      tile_keccak_region good (by simpa only [same] using comp) keccak
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    cases ending <;> cases half <;> simp only [region] at interval <;>
      rcases member with h | h | h <;> omega
  · rfl

/-- The endpoint read has the exact padded truth table of the committed
states. This covers the entire short instance/wire cube for interpolation. -/
theorem read_full_cube {s : Standalone.Layout} (valid : s.valid = true)
    (keyOk : s.key.admissible = true) (words : Nat → UInt64) {id : Nat} {c : Component}
    (comp : s.key.components[id]? = some c) (keccak : c.keccak = true)
    (y instBits wire : Nat) (ending half : Bool) (fits : wire < 2048) (instanceInside : y < 2^instBits)
    (wireWidth : 13 ≤ s.key.inputBits) (instanceWidth : instBits ≤ s.header.instanceBits.toNat)
    (idInside : id < 2^s.key.componentBits) :
    Opening.endpointRead s words
      (statePoint s id (booleanPoint instBits y) (booleanPoint 11 wire) (bitE half) ending) =
      if wire < 1600 ∧ y < (s.statement.counts.getD id 0).toNat
      then bitE (sbit (state s words id y (region ending half)) wire) else 0 := by
  split
  · rename_i live
    exact read_at_cube s valid words id y instBits wire ending half live.1 instanceInside
      wireWidth instanceWidth
  · rename_i outside
    rw [statePoint_cube s id y instBits wire ending half fits instanceInside wireWidth instanceWidth,
      Opening.endpointRead_frame valid]
    suffices h : localBit s words y id (wire+2048*region ending half) = 0 by
      rw [h,bitEmbedding_eval,ite_eq_left rfl]
    by_cases unused : 1600 ≤ wire
    · exact localBit_unused valid keyOk words comp keccak y wire ending half unused fits wireWidth idInside
    · have rb : region ending half ≤ 2 := by cases ending <;> cases half <;> decide
      have ha : wire+2048*region ending half < 2^s.key.inputBits :=
        lt_of_lt_of_le (by omega : wire+2048*region ending half < 2^13)
          (Nat.pow_le_pow_right (by decide) wireWidth)
      exact readWitness_zero valid keyOk _ _ _ _ _ c comp ha
        (lt_of_lt_of_le instanceInside (Nat.pow_le_pow_right (by decide) instanceWidth))
        idInside (Or.inr (by omega))

end RCSModel.Soundness.KeccakEndpoints
end
