module

public import RCSModel.Soundness.FrameRead

/-! At Boolean vertices the six packing coordinates in `openTiled` convert the
64 committed bits to precisely the F64 element read by a word-view tile. -/

@[expose] public section
namespace RCSModel.Soundness.Tiling

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone
open RCSModel.Extraction.PermCS RCSModel.R1CSKeccakPermCS
open RCSModel.Accumulator.TensorSemantics Finset

private theorem indexAt (n i : Nat) (h : i < 2^n) (g acc : E) :
    indexMleFrom g (booleanPoint n i) acc = acc*g^i := by
  induction n generalizing i acc g with
  | zero =>
    have : i = 0 := by simpa using h
    subst i; simp [booleanPoint,indexMleFrom]
  | succ n ih =>
    have bound : i/2 < 2^n := by rw [pow_succ] at h; omega
    simp only [booleanPoint,indexMleFrom,ih _ bound,← pow_mul]
    have parts := Nat.mod_add_div i 2
    rcases Nat.mod_two_eq_zero_or_one i with even | odd
    · have bit : i.testBit 0 = false := by simp [Nat.testBit_eq_decide_div_mod_eq,even]
      rw [even, zero_add] at parts
      simp [bit,parts]
    · have bit : i.testBit 0 = true := by simp [Nat.testBit_eq_decide_div_mod_eq,odd]
      rw [odd] at parts
      have power : g^i = g*g^(2*(i/2)) := by rw [← pow_succ', show 2*(i/2)+1=i by omega]
      have two : (1:E)+1 = 0 := CharTwo.add_self_eq_zero _
      simp [bit,←add_assoc,two,power,mul_assoc]

theorem packing_coordinate (i : Fin 64) : indexMle (booleanPoint 6 i.val) = basis i.val := by
  rw [indexMle,indexAt _ _ i.isLt,one_mul,basis_eq_gen_pow]

theorem pack_dense_word (dense : Nat → UInt64) (k : Nat) :
    ∑ j : Fin 64, indexMle (booleanPoint 6 j.val) * bitEmbedding (denseBit dense (j.val+64*k)) =
      word_to_F128 (dense k) := by
  rw [word_frame_projection]
  apply sum_congr rfl
  intro j _
  have h := j.isLt
  have word : (j.val+64*k)/64=k := by omega
  have bit : (j.val+64*k)%64=j.val := by omega
  simp only [packing_coordinate,denseBit,word,bit,bitEmbedding_eval,Frame.toField]

theorem sum_packed (n : Nat) (f : Nat → E) :
    ∑ i ∈ range (2^(n+6)), f i = ∑ k ∈ range (2^n), ∑ j : Fin 64, f (j.val+64*k) := by
  rw [pow_add,show 2^6=64 by decide,← Fin.sum_univ_eq_sum_range,
    ← Equiv.sum_comp (finProdFinEquiv : Fin (2^n) × Fin 64 ≃ Fin (2^n*64)),Fintype.sum_prod_type]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ ∑ j : Fin 64, f (j.val+64*k)) _

/-- Summing the word part of the actual terminal weight over the dense bit
cube reads the word tile directly. The selector may be any function of the
word address. This also applies to randomized local points. -/
theorem word_part (n : Nat) (dense : Nat → UInt64) (selectWord : List E → E) :
    ∑ i ∈ range (2^(n+6)),
      indexMle ((booleanPoint (n+6) i).take 6) * selectWord ((booleanPoint (n+6) i).drop 6) *
        bitEmbedding (denseBit dense i) =
    ∑ k ∈ range (2^n), selectWord (booleanPoint n k) * word_to_F128 (dense k) := by
  rw [sum_packed]
  apply sum_congr rfl
  intro k _
  have points (j : Fin 64) : booleanPoint (n+6) (j.val+64*k) =
      booleanPoint 6 j.val ++ booleanPoint n k := by
    rw [Nat.add_comm n 6]
    exact booleanPoint_aligned 6 n j.val k j.isLt
  simp only [points]
  have edges (j : Fin 64) :
      (booleanPoint 6 j.val ++ booleanPoint n k).take 6 = booleanPoint 6 j.val ∧
      (booleanPoint 6 j.val ++ booleanPoint n k).drop 6 = booleanPoint n k := by
    constructor
    · simpa only [booleanPoint_length] using List.take_left (l₁ := booleanPoint 6 j.val) (l₂ := booleanPoint n k)
    · simpa only [booleanPoint_length] using List.drop_left (l₁ := booleanPoint 6 j.val) (l₂ := booleanPoint n k)
  simp only [(edges _).1,(edges _).2]
  rw [← pack_dense_word dense k, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

/-- The mixed part of the actual tiling sumcheck recovers both views from a
single dense word commitment. `openTiled` uses this scalar for the main
claim; each extra Keccak endpoint uses only its bit summand. -/
theorem mixed_read {s : Standalone.Layout} (ok : s.valid = true) (dense : Nat → UInt64)
    (a y z : Nat) :
    let n := s.header.wordBits.toNat
    let p := cubeLocal s.key.inputBits s.header.instanceBits.toNat s.key.componentBits a y z
    ∑ i ∈ range (2^(n+6)),
      (indexMle ((booleanPoint (n+6) i).take 6) * s.initial .word p ((booleanPoint (n+6) i).drop 6) +
        s.initial .bit p (booleanPoint (n+6) i)) * bitEmbedding (denseBit dense i) =
      F64_to_F128 (localWord s dense y z a) + bitEmbedding (localBit s dense y z a) := by
  dsimp only
  simp only [add_mul,sum_add_distrib]
  rw [word_part]
  rw [localBit_eq,localWord_eq]
  congr 1
  · simpa [sourceBits] using dense_read ok .word a y z (fun i ↦ word_to_F128 (dense i))
  · simpa [sourceBits] using dense_read ok .bit a y z (fun i ↦ bitEmbedding (denseBit dense i))

/-- The term unused by a component's view is identically zero after applying
the opening selector. The scalar restored by the opening is consequently the
same column read that evaluates its native affine constraints. -/
theorem mixed_read_column {s : Standalone.Layout} (ok : s.valid = true) (keyOk : s.key.admissible = true)
    (component : R1cs) (layout : Standalone.Component) (dense : Nat → UInt64) (a y z : Nat)
    (look : s.key.components[z]? = some layout) (ha : a < 2^s.key.inputBits)
    (hy : y < 2^s.header.instanceBits.toNat) (hz : z < 2^s.key.componentBits)
    (view : layout.viewAt a = if a < 64*component.bitWords then .bit else .word) :
    F64_to_F128 (localWord s dense y z a) + bitEmbedding (localBit s dense y z a) =
      columnRead s component dense y z a := by
  unfold columnRead
  split
  · rename_i bit
    rw [ite_eq_left bit] at view
    rw [localWord_eq,readWitness_zero ok keyOk _ _ _ _ _ layout look ha hy hz
      (Or.inl (by simp [view])),zero_add]
  · rename_i word
    rw [ite_eq_right word] at view
    rw [localBit_eq,readWitness_zero ok keyOk _ _ _ _ _ layout look ha hy hz
      (Or.inl (by simp [view])),add_zero]

end RCSModel.Soundness.Tiling
