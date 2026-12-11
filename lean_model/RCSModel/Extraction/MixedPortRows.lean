module

public import RCSModel.Extraction.PortProjection
public import RCSModel.Extraction.NativeRows

/-! Evaluating the compiled port row on mixed bit/word columns reads just
one physical frame. The equality applies to any witness and both bus sides. -/

@[expose] public section
namespace RCSModel.Extraction.PermCS.NativeAgreement

open RCSModel.R1CSKeccakPermCS

def bitValue {n : Nat} (w : Fin n → UInt64) (j : Nat) : F128 :=
  if physicalBit w j = 0 then 0 else 1

def wordValue {n : Nat} (w : Fin n → UInt64) (j : Nat) : F128 :=
  if h : j < n then word_to_F128 (w ⟨j,h⟩) else 0

private theorem wholeSum {n} (w : Fin n → UInt64) (sources : List Nat) :
    (∑ c : Fin (64*n),
      (sources.map (fun s ↦ if c.val/64 = s then basis (c.val%64) else 0)).sum *
      (frameOfWords w).toField c) = (sources.map (wordValue w)).sum := by
  induction sources with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,ih]
    simpa only [one_mul,wordValue] using congrArg (· + (ss.map (wordValue w)).sum) (nativeWord w s 1)

private theorem bitSum {n} (w : Fin n → UInt64) (terms : List (Nat × Nat)) :
    (∑ c : Fin (64*n),
      (terms.map (fun (j,mask) ↦ if c.val = j then word_to_F128 mask.toUInt64 else 0)).sum *
      (frameOfWords w).toField c) =
    (terms.map (fun (j,mask) ↦ word_to_F128 mask.toUInt64 * bitValue w j)).sum := by
  induction terms with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨j,mask⟩ := x
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,ih,nativeBit,bitValue]

theorem expanded_word {n} (w : Fin n → UInt64) (s : Nat) :
    ((List.range 64).map fun b ↦ basis b * bitValue w (64*s+b)).sum = wordValue w s := by
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_range]
  have address (b : Fin 64) : (64*s+b.val)/64 = s ∧ (64*s+b.val)%64 = b.val := by
    have := b.isLt
    constructor <;> omega
  by_cases fits : s < n
  · rw [wordValue,dite_eq_left fits,word_frame_projection]
    apply Finset.sum_congr rfl
    intro b _
    simp only [bitValue,physicalBit,(address b).1,dite_eq_left fits,(address b).2,Frame.toField]
  · simp [bitValue,physicalBit,(address _).1,fits,wordValue]

private theorem packed_word {n} (w : Fin n → UInt64) (s prefixWords : Nat) :
    ((if s < prefixWords then (List.range 64).map (fun b ↦ (64*s+b,2^b))
      else [(64*prefixWords+(s-prefixWords),1)] : List (Nat × Nat)).map
        (fun (j,v) ↦ word_to_F128 v.toUInt64 * readNative prefixWords w j)).sum = wordValue w s := by
  by_cases low : s < prefixWords
  · simp only [low,ite_true,List.map_map]
    rw [← expanded_word]
    apply congrArg List.sum
    apply List.map_congr_left
    intro b hb
    have h : 64*s+b < 64*prefixWords := by have := List.mem_range.mp hb; omega
    simp [readNative,h,basis,bitValue]
  · have high : ¬64*prefixWords+(s-prefixWords) < 64*prefixWords := by omega
    have eq : prefixWords+(64*prefixWords+(s-prefixWords))-64*prefixWords = s := by omega
    simp only [low,ite_false,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      readNative,high,eq,show word_to_F128 (1 : Nat).toUInt64 = 1 from rfl,one_mul,wordValue]

private theorem mixedContract {n} (w : Fin n → UInt64) (prefixWords : Nat) (word : PortWord)
    (lowBits : ∀ t ∈ (projection word).bits, t.1 < 64*prefixWords) :
    ((mixedTerms prefixWords word).map
      (fun (j,v) ↦ word_to_F128 v.toUInt64 * readNative prefixWords w j)).sum =
    ∑ c : Fin (64*n), word.linear c.val * (frameOfWords w).toField c := by
  simp_rw [← projection_linear word]
  simp only [Projection.linear,add_mul,Finset.sum_add_distrib,wholeSum,bitSum,mixedTerms,
    List.map_append,List.sum_append]
  apply congrArg₂ (· + ·)
  · induction (projection word).whole with
    | nil => simp
    | cons s ss ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,packed_word,ih,List.map_cons,List.sum_cons]
  · apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨j,v⟩ mem
    simp [readNative,lowBits _ mem,bitValue]

/-- Equality between the entries actually sent to the matrix evaluator and
the corresponding affine row of the extracted abstract component. -/
theorem mixed_port {n} (w : Fin n → UInt64) (word : PortWord) (layout : Layout)
    (prefixWords id channel row : Nat) (mixed : layout.booleanWords = some prefixWords)
    (lowBits : ∀ t ∈ (projection word).bits, t.1 < 64*prefixWords) :
    ((lowerPort id channel row layout word).map (sparseValue (readNative prefixWords w))).sum =
      (∑ c : Fin (64*n), word.linear c.val * (frameOfWords w).toField c) + word.affineConstant := by
  simp only [lowerPort,mixed,List.map_append,List.sum_append,emit_eval,Option.elim,mul_one,constant_exact]
  rw [← mixedContract w prefixWords word lowBits]
  congr 1
  induction mixedTerms prefixWords word with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨j,v⟩ := x
    simp only [List.flatMap_cons,List.map_append,List.sum_append,emit_eval,Option.elim,ih,
      List.map_cons,List.sum_cons]

end RCSModel.Extraction.PermCS.NativeAgreement
