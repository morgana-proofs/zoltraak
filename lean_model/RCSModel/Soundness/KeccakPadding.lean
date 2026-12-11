module

public import RCSModel.Standalone.Keccak
public import RCSModel.Soundness.Support
public import RCSModel.Accumulator.WeightsAtCube
public import LeanVM.Protocol.Keccak.LayerSum

/-! The actual χ verifier's instance suppression, including a partial 16-pack.
The sum is over live instances only. The half selector is an independent
coordinate and does not change the instance activity predicate. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakPadding

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open CompPoly CMlPolynomialEval Finset
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Accumulator.TensorSemantics

theorem eqIndex_product (point : List E) (index : Nat) :
    eqIndex point index = ∏ bit : Fin point.length,
      if index.testBit bit.val then point[bit.val] else 1+point[bit.val] := by
  have list : (point.zipIdx.map fun (r,bit) => if index.testBit bit then r else 1+r) =
      List.ofFn (fun bit : Fin point.length =>
        if index.testBit bit.val then point[bit.val] else 1+point[bit.val]) := by
    apply List.ext_getElem <;> simp
  rw [eqIndex,prodE,← List.prod_eq_foldl,list,List.prod_ofFn]

theorem lagrange_eqIndex (point : List E) (index : Fin (2^point.length)) :
    (lagrangeBasis (EndToEnd.Front.vecList point))[index.val] = eqIndex point index.val := by
  rw [lagrangeBasis_getElem_nat _ index.isLt,eqIndex_product]
  apply Finset.prod_congr rfl
  intro bit _
  simp only [EndToEnd.Front.vecList,Vector.getElem_ofFn,Fin.getElem_fin,CharTwo.sub_eq_add]
  simp [List.getD_eq_getElem?_getD]

/-- The logarithmic implementation of the prefix selector is exactly its
full-cube MLE at arbitrary extension-field points, not only Boolean points. -/
theorem liveWeight_sum (point : List E) (count : Nat) (fits : count ≤ 2^point.length) :
    liveWeight point count = ∑ index ∈ range (2^point.length),
      if index < count then eqIndex point index else 0 := by
  have padding := EndToEnd.Front.paddingWeight_eq_padWeight point count fits
  rw [Bus.padWeight,evalMle_eq_sum] at padding
  have padded : paddingWeight point count = ∑ index ∈ range (2^point.length),
      if count ≤ index then eqIndex point index else 0 := by
    rw [padding,Finset.sum_range]
    apply Finset.sum_congr rfl
    intro index _
    simp only [Vector.getElem_ofFn,Fin.getElem_fin,lagrange_eqIndex]
    split <;> simp_all
  have all : ∑ index ∈ range (2^point.length), eqIndex point index = 1 := by
    simpa only [eqIndex_eq_eqAt] using sum_eqAt point
  have split : (∑ index ∈ range (2^point.length), eqIndex point index) =
      (∑ index ∈ range (2^point.length), if index < count then eqIndex point index else 0) +
      (∑ index ∈ range (2^point.length), if count ≤ index then eqIndex point index else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro index _
    by_cases less : index < count
    · simp [less,Nat.not_le.mpr less]
    · simp [less,Nat.le_of_not_gt less]
  rw [all] at split
  unfold liveWeight
  rw [padded,split]
  have cancel := CharTwo.add_self_eq_zero
    (∑ index ∈ range (2^point.length), if count ≤ index then eqIndex point index else 0)
  linear_combination cancel

/-- The code's factored full-pack plus partial-pack expression. -/
def activeWeight (mu high : List E) (count : Nat) : E :=
  sumE mu * liveWeight high (count/16) + eqIndex high (count/16) * sumE (mu.take (count%16))

theorem sumE_take (mu : List E) (n : Nat) (fits : n ≤ mu.length) :
    sumE (mu.take n) = ∑ i ∈ range n, mu.getD i 0 := by
  rw [sumE,← List.sum_eq_foldl]
  have table : mu.take n = List.ofFn (fun i : Fin n => mu.getD i.val 0) := by
    apply List.ext_getElem
    · simp [fits]
    · intro i hi hj
      simp only [List.getElem_take,List.getElem_ofFn]
      have im : i < mu.length := by
        have bound := hi
        simp only [List.length_take] at bound
        omega
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem im]
  rw [table,List.sum_ofFn,Finset.sum_range]

/-- Every complete pack contributes all sixteen weights and the final pack
contributes exactly its live prefix. This is the actual native suppression
formula, including the capacity boundary and counts below sixteen. -/
theorem activeWeight_sum (mu high : List E) (count : Nat) (width : mu.length = 16)
    (fits : count ≤ 16*2^high.length) :
    activeWeight mu high count =
      ∑ group ∈ range (2^high.length), eqIndex high group *
        ∑ low ∈ range 16, if 16*group+low < count then mu.getD low 0 else 0 := by
  have rem_lt : count%16 < 16 := Nat.mod_lt count (by norm_num)
  have quotient : count/16 ≤ 2^high.length := by omega
  have full : sumE mu = ∑ i ∈ range 16, mu.getD i 0 := by
    have all := sumE_take mu 16 (by omega)
    rw [List.take_of_length_le (by omega)] at all
    exact all
  have tailSum : (∑ i ∈ range 16, if i < count%16 then mu.getD i 0 else 0) =
      sumE (mu.take (count%16)) := by
    rw [sumE_take mu _ (by omega)]
    calc
      _ = ∑ i ∈ range (count%16), if i < count%16 then mu.getD i 0 else 0 := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega : count%16 ≤ 16))
        intro i _ outside
        have hi : ¬ i < count%16 := by simpa only [Finset.mem_range] using outside
        simp [hi]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i inside
        simp only [Finset.mem_range] at inside
        simp [inside]
  have pack (group : Nat) : (∑ low ∈ range 16, if 16*group+low < count then mu.getD low 0 else 0) =
      (if group < count/16 then sumE mu else 0) +
        (if group = count/16 then sumE (mu.take (count%16)) else 0) := by
    have division := Nat.mod_add_div count 16
    by_cases less : group < count/16
    · have ne : group ≠ count/16 := Nat.ne_of_lt less
      simp only [less,ne,ite_true,ite_false,add_zero,full]
      apply Finset.sum_congr rfl
      intro low inside
      have lo : low < 16 := Finset.mem_range.mp inside
      rw [ite_eq_left (by omega)]
    · by_cases equal : group = count/16
      · subst group
        simp only [Nat.lt_irrefl,ite_false,ite_true,zero_add]
        rw [← tailSum]
        apply Finset.sum_congr rfl
        intro low _
        have condition : 16*(count/16)+low < count ↔ low < count%16 := by omega
        simp only [condition]
      · have larger : count/16 < group := by omega
        simp only [less,equal,ite_false,zero_add]
        apply Finset.sum_eq_zero
        intro low _
        rw [ite_eq_right (by omega)]
  simp_rw [pack,mul_add]
  rw [Finset.sum_add_distrib]
  have left : (∑ group ∈ range (2^high.length),
      eqIndex high group * (if group < count/16 then sumE mu else 0)) =
        sumE mu * liveWeight high (count/16) := by
    rw [liveWeight_sum high _ quotient,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro group _
    split <;> simp_all [mul_comm]
  rw [left]
  unfold activeWeight
  congr 1
  by_cases inside : count/16 < 2^high.length
  · rw [Finset.sum_eq_single (count/16)]
    · simp
    · intro group _ ne
      simp [ne]
    · exact fun outside => (outside (Finset.mem_range.mpr inside)).elim
  · have zero : count%16 = 0 := by
      have division := Nat.mod_add_div count 16
      omega
    simp [zero,sumE]

private theorem sum_filterMap {α : Type} (list : List α) (f : α → Option E) :
    sumE (list.filterMap f) = sumE (list.map fun a => (f a).getD 0) := by
  have sum_list (xs : List E) : sumE xs = xs.sum := by rw [sumE,← List.sum_eq_foldl]
  simp only [sum_list]
  induction list with
  | nil => rfl
  | cons a tail ih =>
    cases value : f a <;> simp [value,ih]

theorem iota_slice (weights : List E) (rc : UInt64) (wide : 64 ≤ weights.length) :
    sumE ((weights.take 64).zipIdx.filterMap fun (w,b) =>
      if rc.toNat.testBit b then some w else none) = iotaW rc weights := by
  rw [sum_filterMap]
  have table : ((weights.take 64).zipIdx.map fun (w,b) =>
      ((if rc.toNat.testBit b then some w else none) : Option E).getD 0) =
      List.ofFn (fun i : Fin 64 => if rc.toNat.testBit i.val then weights.getD i.val 0 else 0) := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left wide]
    · intro i hi hj
      have bounded : i < weights.length := by
        have len := hi
        simp only [List.length_map,List.length_zipIdx,List.length_take] at len
        omega
      simp only [List.getElem_map,List.getElem_zipIdx,List.getElem_take,List.getElem_ofFn]
      have get : weights.getD i 0 = weights[i] := by
        simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem bounded]
      rw [get]
      simp only [Nat.zero_add]
      split <;> rfl
  rw [table,sumE,← List.sum_eq_foldl,List.sum_ofFn,iotaW,Finset.sum_range]

/-- The native half-first affine iota interpolation is the two-segment MLE.
This factors separately from the instance suppression, exactly as in Rust. -/
theorem iota_half (weights : List E) (depth : Nat) (half : E) (wide : 64 ≤ weights.length) :
    ChiClaim.iota weights depth half =
      (1+half)*iotaW (keccakRC.getD depth 0) weights +
        half*iotaW (keccakRC.getD (depth+12) 0) weights := by
  dsimp only [ChiClaim.iota]
  rw [iota_slice weights _ wide,iota_slice weights _ wide]
  ring

/-- The entire iota correction is the sum of the real live instances in both
12-round segments. Its cost is independent of the number of padded instances. -/
theorem iota_active_sum (weights mu high : List E) (depth count : Nat) (half : E)
    (wide : 64 ≤ weights.length) (width : mu.length = 16) (fits : count ≤ 16*2^high.length) :
    ChiClaim.iota weights depth half * activeWeight mu high count =
      ((1+half)*iotaW (keccakRC.getD depth 0) weights +
        half*iotaW (keccakRC.getD (depth+12) 0) weights) *
      (∑ group ∈ range (2^high.length), eqIndex high group *
        ∑ low ∈ range 16, if 16*group+low < count then mu.getD low 0 else 0) := by
  rw [iota_half weights depth half wide,activeWeight_sum mu high count width fits]

end RCSModel.Soundness.KeccakPadding
end
