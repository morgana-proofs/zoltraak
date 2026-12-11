module

public import RCSModel.Accumulator.WeightsAtCube
public import LeanVM.Facts.Layout
public import Mathlib.Data.List.GetD
public import LeanVM.ToMathlib.List

/-! The optimized standalone fresh-matrix lookup computes the same functional
as contraction with the concrete accumulator weight. -/
@[expose] public section
namespace RCSModel.Accumulator.TensorSemantics

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr

private theorem sumE_eq_sum (list : List E) : sumE list = list.sum := by
  simp only [sumE,← List.sum_eq_foldl]

private theorem sumE_range (n : Nat) (f : Nat → E) :
    sumE ((List.range n).map f) = ∑ i ∈ Finset.range n, f i := by
  rw [sumE_eq_sum,← List.sum_toFinset (f := f) List.nodup_range,List.toFinset_range]

def rowWeight (o : Operands) (s : Shape) (i : Nat) (row : List E) : E :=
  if i < 3 then eqEval row o.native else if i < 6 then eqEval row o.boolean else
    (sumE (o.gamma.zipIdx.map fun (v,j) ↦ v*eqIndex (row.take (log2Ceil s.tupleWords)) j)) *
    eqEval (o.slot.take s.slotBits) ((row.drop (log2Ceil s.tupleWords)).take s.slotBits) *
    eqIndex (o.slot.drop s.slotBits) 0 * eqIndex (row.drop (log2Ceil s.tupleWords+s.slotBits)) 0

theorem operands_channel_select (o : Operands) (s : Shape) (channel : Fin 8) (row : List E) :
    o.weight s (booleanPoint 3 channel) row = o.scales.getD channel 0*rowWeight o s channel row := by
  unfold Operands.weight
  rw [sumE_range,Finset.sum_eq_single channel.val]
  · rw [eqIndex_booleanPoint 3 channel channel channel.isLt channel.isLt]
    simp only [ite_true,mul_one,rowWeight]
  · intro i member different
    rw [eqIndex_booleanPoint 3 channel i channel.isLt (Finset.mem_range.mp member)]
    simp only [different,ite_false,mul_zero,zero_mul]
  · intro missing
    exact False.elim (missing (Finset.mem_range.mpr channel.isLt))

theorem gamma_select (gamma : List E) (bits index : Nat)
    (fits : gamma.length ≤ 2^bits) (live : index%2^bits < gamma.length) :
    sumE (gamma.zipIdx.map fun (v,j) ↦ v*eqIndex (booleanPoint bits index) j) =
      gamma.getD (index%2^bits) 0 := by
  rw [sumE_eq_sum,← List.mapIdx_eq_zipIdx_map (f := fun j v ↦ v*eqIndex (booleanPoint bits index) j),
    List.mapIdx_eq_ofFn,List.sum_ofFn]
  let selected : Fin gamma.length := ⟨index%2^bits,live⟩
  rw [Finset.sum_eq_single selected]
  · rw [← booleanPoint_mod bits index,
      eqIndex_booleanPoint bits (index%2^bits) selected (Nat.mod_lt _ (by positivity))
        (selected.isLt.trans_le fits)]
    simp only [selected,ite_true,mul_one,List.get_eq_getElem,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem live,Option.getD_some]
  · intro i _ different
    rw [← booleanPoint_mod bits index,
      eqIndex_booleanPoint bits (index%2^bits) i (Nat.mod_lt _ (by positivity)) (i.isLt.trans_le fits)]
    have different' : i.val ≠ index%2^bits := fun equal ↦ different (Fin.ext equal)
    simp only [different',ite_false,mul_zero]
  · intro missing
    exact False.elim (missing (Finset.mem_univ selected))

theorem eqIndex_booleanPoint_zero (bits : Nat) : eqIndex (booleanPoint bits 0) 0 = 1 := by
  rw [eqIndex_booleanPoint bits 0 0 (by positivity) (by positivity)]
  rfl

theorem eqIndex_append (left right : List E) (index : Nat) :
    eqIndex (left++right) index = eqIndex left index*eqIndex right (index/2^left.length) := by
  simp only [eqIndex_eq_basis,basis_append]

structure TensorDimensions (s : Shape) (q : TensorClaim) : Prop where
  native : q.operands.native.length = s.outputBits
  boolean : q.operands.boolean.length = s.outputBits
  slot : q.operands.slot.length = max s.slotBits 1
  gamma : q.operands.gamma.length = s.tupleWords
  source : q.source.length = 1+s.inputBits
  gateComponents : q.gateComponents.length = s.componentBits
  sourceComponents : q.sourceComponents.length = s.componentBits

theorem tuple_at_cube (o : Operands) (s : Shape) (row : Nat)
    (slot_length : o.slot.length = max s.slotBits 1)
    (gamma_fits : o.gamma.length ≤ 2^(log2Ceil s.tupleWords))
    (gamma_live : row%2^(log2Ceil s.tupleWords) < o.gamma.length)
    (slot_live : row/2^(log2Ceil s.tupleWords) < 2^s.slotBits)
    (width : log2Ceil s.tupleWords+s.slotBits ≤ s.outputBits) :
    (sumE (o.gamma.zipIdx.map fun (v,j) ↦ v*eqIndex
      ((booleanPoint s.outputBits row).take (log2Ceil s.tupleWords)) j)) *
      eqEval (o.slot.take s.slotBits)
        (((booleanPoint s.outputBits row).drop (log2Ceil s.tupleWords)).take s.slotBits) *
      eqIndex (o.slot.drop s.slotBits) 0 *
      eqIndex ((booleanPoint s.outputBits row).drop (log2Ceil s.tupleWords+s.slotBits)) 0 =
      o.gamma.getD (row%2^(log2Ceil s.tupleWords)) 0 *
        eqIndex o.slot (row/2^(log2Ceil s.tupleWords)) := by
  let words := log2Ceil s.tupleWords
  have w : words ≤ s.outputBits := by omega
  have after_w : s.slotBits ≤ s.outputBits-words := by omega
  rw [booleanPoint_take _ _ _ w,gamma_select _ _ _ gamma_fits gamma_live]
  rw [booleanPoint_drop _ _ _ w,booleanPoint_take _ _ _ after_w,
    booleanPoint_drop _ _ _ width]
  have tailZero : row/2^(words+s.slotBits) = 0 := by
    rw [pow_add,← Nat.div_div_eq_div_mul]
    exact Nat.div_eq_of_lt slot_live
  rw [tailZero,eqIndex_booleanPoint_zero,mul_one]
  have slotWidth : (o.slot.take s.slotBits).length = s.slotBits := by
    simp only [List.length_take,slot_length,Nat.min_eq_left (Nat.le_max_left _ _)]
  have slotEval := eqEval_booleanPoint (o.slot.take s.slotBits) (row/2^words)
  rw [slotWidth] at slotEval
  rw [slotEval]
  have split := eqIndex_append (o.slot.take s.slotBits) (o.slot.drop s.slotBits) (row/2^words)
  rw [List.take_append_drop,slotWidth,Nat.div_eq_of_lt slot_live] at split
  rw [split]
  ring

def scalarRow (o : Operands) (s : Shape) (channel row : Nat) : E :=
  if channel < 3 then eqIndex o.native row else if channel < 6 then eqIndex o.boolean row else
    o.gamma.getD (row%2^(log2Ceil s.tupleWords)) 0 * eqIndex o.slot (row/2^(log2Ceil s.tupleWords))

theorem rowWeight_at_cube (q : TensorClaim) (s : Shape) (dimensions : TensorDimensions s q)
    (channel row : Nat) (width : log2Ceil s.tupleWords+s.slotBits ≤ s.outputBits)
    (ports : 6 ≤ channel → row%2^(log2Ceil s.tupleWords) < s.tupleWords ∧
      row/2^(log2Ceil s.tupleWords) < 2^s.slotBits) :
    rowWeight q.operands s channel (booleanPoint s.outputBits row) = scalarRow q.operands s channel row := by
  unfold rowWeight scalarRow
  split_ifs with native boolean
  · rw [eqEval_comm]
    have h := eqEval_booleanPoint q.operands.native row
    rw [dimensions.native] at h
    exact h
  · rw [eqEval_comm]
    have h := eqEval_booleanPoint q.operands.boolean row
    rw [dimensions.boolean] at h
    exact h
  · exact tuple_at_cube _ _ _ dimensions.slot
      (by rw [dimensions.gamma]; exact le_two_pow_log2Ceil _)
      (by rw [dimensions.gamma]; exact (ports (by omega)).1) (ports (by omega)).2 width

theorem tensor_weight_axes (s : Shape) (q : TensorClaim) (channel row source component : List E)
    (hc : channel.length = 3) (hr : row.length = s.outputBits) (hs : source.length = 1+s.inputBits) :
    q.weight s (channel++(row++(source++component))) =
      q.operands.weight s channel row*eqEval q.source source*triple q.gateComponents q.sourceComponents component := by
  have c : (channel++(row++(source++component))).take 3 = channel := by
    simpa only [hc] using (List.take_left (l₁ := channel) (l₂ := row++(source++component)))
  have cr : (channel++(row++(source++component))).drop 3 = row++(source++component) := by
    simpa only [hc] using (List.drop_left (l₁ := channel) (l₂ := row++(source++component)))
  have r : (row++(source++component)).take s.outputBits = row := by
    simpa only [hr] using (List.take_left (l₁ := row) (l₂ := source++component))
  have rest : (channel++(row++(source++component))).drop (3+s.outputBits) = source++component := by
    rw [← List.drop_drop,cr]
    simpa only [hr] using (List.drop_left (l₁ := row) (l₂ := source++component))
  have st : (source++component).take (1+s.inputBits) = source := by
    simpa only [hs] using (List.take_left (l₁ := source) (l₂ := component))
  have sd : (source++component).drop (1+s.inputBits) = component := by
    simpa only [hs] using (List.drop_left (l₁ := source) (l₂ := component))
  simp only [TensorClaim.weight,c,cr,r,rest,st,sd]

theorem tensor_weight_cube_axes (s : Shape) (q : TensorClaim) (dimensions : TensorDimensions s q)
    (channel : Fin 8) (row source component : Nat)
    (width : log2Ceil s.tupleWords+s.slotBits ≤ s.outputBits)
    (ports : 6 ≤ channel.val → row%2^(log2Ceil s.tupleWords) < s.tupleWords ∧
      row/2^(log2Ceil s.tupleWords) < 2^s.slotBits) :
    q.weight s (booleanPoint 3 channel ++ (booleanPoint s.outputBits row ++
      (booleanPoint (1+s.inputBits) source ++ booleanPoint s.componentBits component))) =
      q.operands.scales.getD channel 0*scalarRow q.operands s channel row *
        eqIndex q.source source * eqIndex q.gateComponents component*eqIndex q.sourceComponents component := by
  rw [tensor_weight_axes _ _ _ _ _ _ (booleanPoint_length _ _) (booleanPoint_length _ _)
      (booleanPoint_length _ _),operands_channel_select,rowWeight_at_cube _ _ dimensions _ _ width ports]
  have src := eqEval_booleanPoint q.source source
  rw [dimensions.source] at src
  have cmp := triple_booleanPoint q.gateComponents q.sourceComponents
    (dimensions.gateComponents.trans dimensions.sourceComponents.symm) component
  rw [dimensions.gateComponents] at cmp
  rw [src,cmp]
  ring

theorem booleanPoint_entry (s : Shape) (entry : Standalone.Entry)
    (row : entry.row < 2^s.outputBits) (source : entry.sourceIndex < 2^(1+s.inputBits)) :
    booleanPoint s.tensorBits (entryIndex s entry) =
      booleanPoint 3 entry.channel ++ (booleanPoint s.outputBits entry.row ++
        (booleanPoint (1+s.inputBits) entry.sourceIndex ++ booleanPoint s.componentBits entry.component)) := by
  have sizes : s.tensorBits = 3+(s.outputBits+((1+s.inputBits)+s.componentBits)) := by
    unfold Shape.tensorBits
    omega
  rw [sizes]
  change booleanPoint (3+(s.outputBits+((1+s.inputBits)+s.componentBits)))
    (entry.channel.val+2^3*(entry.row+2^s.outputBits*(entry.sourceIndex+2^(1+s.inputBits)*entry.component))) = _
  rw [booleanPoint_aligned 3 _ _ _ entry.channel.isLt,booleanPoint_aligned _ _ _ _ row,
    booleanPoint_aligned _ _ _ _ source]

theorem tensor_weight_at_entry (s : Shape) (q : TensorClaim) (dimensions : TensorDimensions s q)
    (entry : Standalone.Entry) (row : entry.row < 2^s.outputBits)
    (source : entry.sourceIndex < 2^(1+s.inputBits))
    (width : log2Ceil s.tupleWords+s.slotBits ≤ s.outputBits)
    (ports : 6 ≤ entry.channel.val → entry.row%2^(log2Ceil s.tupleWords) < s.tupleWords ∧
      entry.row/2^(log2Ceil s.tupleWords) < 2^s.slotBits) :
    q.weight s (booleanPoint s.tensorBits (entryIndex s entry)) =
      q.operands.scales.getD entry.channel 0*scalarRow q.operands s entry.channel entry.row *
        eqIndex q.source entry.sourceIndex * eqIndex q.gateComponents entry.component*
          eqIndex q.sourceComponents entry.component := by
  rw [booleanPoint_entry s entry row source]
  exact tensor_weight_cube_axes s q dimensions entry.channel entry.row entry.sourceIndex entry.component width ports

theorem getD_zip_product (left right : List E) (index : Nat) :
    (List.zipWith (·*·) left right).getD index 0 = left.getD index 0*right.getD index 0 := by
  induction left generalizing right index with
  | nil => simp
  | cons a left ih =>
    cases right with
    | nil => simp
    | cons b right =>
      cases index with
      | zero => rfl
      | succ index => simpa only [List.zipWith_cons_cons,List.getD_cons_succ] using ih right index

theorem foldl_add_map {α : Type} (list : List α) (f : α → E) (initial : E) :
    list.foldl (fun acc a ↦ acc+f a) initial = initial+(list.map f).sum := by
  induction list generalizing initial with
  | nil => simp
  | cons a list ih => simp only [List.foldl_cons,ih,List.map_cons,List.sum_cons]; ring

def EntrySelectorBounds (key : Standalone.Key) : Prop :=
  ∀ entry ∈ key.allEntries, entry.component < 2^key.componentBits ∧
    (6 ≤ entry.channel.val → entry.row%2^(log2Ceil key.tupleWords) < key.tupleWords ∧
      entry.row/2^(log2Ceil key.tupleWords) < 2^key.slotBits)

/-- The optimized native evaluator applies precisely the same fresh tensor
functional. Array lookups, Boolean/native channels and tuple padding are all
accounted for; the hypotheses are shape/bounds checked by the key decoder. -/
theorem freshValue_eq_contraction (key : Standalone.Key) (q : TensorClaim)
    (dimensions : TensorDimensions key.toShape q) (bounds : EntryBounds key)
    (selectors : EntrySelectorBounds key)
    (width : log2Ceil key.tupleWords+key.slotBits ≤ key.outputBits) :
    key.freshValue q = contraction (programEntries key) key.tensorBits (q.weight key.toShape) := by
  unfold Standalone.Key.freshValue contraction programEntries
  rw [foldl_add_map,zero_add,sumE_eq_sum]
  simp only [List.map_map]
  apply congrArg (List.sum : List E → E)
  apply List.map_congr_left
  intro entry member
  dsimp only [Function.comp_apply]
  rw [tensor_weight_at_entry _ q dimensions entry (bounds entry member).1
    (bounds entry member).2 width (selectors entry member).2]
  simp only [List.getD_toArray,getD_zip_product]
  have native : entry.row < 2^q.operands.native.length := by rw [dimensions.native]; exact (bounds entry member).1
  have boolean : entry.row < 2^q.operands.boolean.length := by rw [dimensions.boolean]; exact (bounds entry member).1
  have gate : entry.component < 2^q.gateComponents.length := by
    rw [dimensions.gateComponents]; exact (selectors entry member).1
  have source : entry.component < 2^q.sourceComponents.length := by
    rw [dimensions.sourceComponents]; exact (selectors entry member).1
  rw [kernelAt_eqIndex _ _ gate,kernelAt_eqIndex _ _ source]
  unfold scalarRow
  split_ifs with hn hb
  · rw [kernelAt_eqIndex _ _ native]
    ring
  · rw [kernelAt_eqIndex _ _ boolean]
    ring
  · have slot : entry.row/2^(log2Ceil key.tupleWords) < 2^q.operands.slot.length := by
      rw [dimensions.slot]
      exact ((selectors entry member).2 (by omega)).2.trans_le
        (Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _))
    rw [kernelAt_eqIndex _ _ slot]
    ring

end RCSModel.Accumulator.TensorSemantics
end
