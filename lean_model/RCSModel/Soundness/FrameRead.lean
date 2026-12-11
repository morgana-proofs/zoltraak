module

public import RCSModel.Soundness.TiledWitness
public import RCSModel.Extraction.NativeRows
public import RCSModel.Extraction.BooleanRead

/-! Recover one physical component frame from the packed PCS words. A bit
address uses one of the 64 slices of a word in that same commitment. -/

@[expose] public section
namespace RCSModel.Soundness.Tiling

open LeanVM.Parameters RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

abbrev bitEmbedding := embedF2

theorem bitEmbedding_eval (b : ZMod 2) : bitEmbedding b = if b = 0 then 0 else 1 :=
  embedF2_eq b

def denseBit (dense : Nat → UInt64) (i : Nat) : ZMod 2 :=
  wordFrame (dense (i/64)) ⟨i%64,Nat.mod_lt _ (by decide)⟩

def localBit (s : Standalone.Layout) (dense : Nat → UInt64) (y z i : Nat) : ZMod 2 :=
  readWitness s .bit i y z (denseBit dense)

def localWord (s : Standalone.Layout) (dense : Nat → UInt64) (y z i : Nat) : F64 :=
  readWitness s .word i y z (fun j ↦ word_to_F64 (dense j))

theorem localBit_eq (s : Standalone.Layout) (w : Nat → UInt64) (y z i : Nat) :
    bitEmbedding (localBit s w y z i) =
      readWitness s .bit i y z (fun j ↦ bitEmbedding (denseBit w j)) :=
  map_readWitness bitEmbedding.toAddMonoidHom _ _ _ _ _ _

theorem localWord_eq (s : Standalone.Layout) (w : Nat → UInt64) (y z i : Nat) :
    F64_to_F128 (localWord s w y z i) = readWitness s .word i y z (fun j ↦ word_to_F128 (w j)) :=
  map_readWitness (algebraMap F64 F128).toAddMonoidHom _ _ _ _ _ _

/-- The Boolean prefix is reassembled into words. A native suffix word has a
single local coordinate after the prefix's bit coordinates. -/
def componentWords (s : Standalone.Layout) (c : R1cs) (dense : Nat → UInt64) (y z : Nat)
    (j : Fin c.witnessWords) : UInt64 :=
  if j.val < c.bitWords then packedFrame (fun b ↦ localBit s dense y z (64*j.val+b.val))
  else (localWord s dense y z (64*c.bitWords + (j.val-c.bitWords))).lane

def componentFrame (s : Standalone.Layout) (c : R1cs) (dense : Nat → UInt64) (y z : Nat) :
    Frame (64*c.witnessWords) := frameOfWords (componentWords s c dense y z)

theorem prefix_bit (s : Standalone.Layout) (c : R1cs) (w : Nat → UInt64) (y z : Nat)
    (i : Fin (64*c.witnessWords)) (hi : i.val < 64*c.bitWords) :
    componentFrame s c w y z i = localBit s w y z i.val := by
  have wi : i.val/64 < c.witnessWords := by have := i.isLt; omega
  have inPrefix : i.val/64 < c.bitWords := by omega
  simp only [componentFrame,frameOfWords,physicalBit,dite_eq_left wi,componentWords,
    inPrefix,ite_true,packedFrame,wordFrame,packedBits_getLsb,
    Nat.mul_comm, Nat.div_add_mod, decide_eq_true_eq]
  have binary (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
  rcases binary (localBit s w y z i.val) with h | h <;> simp [h]

/-- The suffix of the recovered frame returns the same field-word read as the
tiling selector. No second witness is needed for mixed native/Boolean gates. -/
theorem suffix_word (s : Standalone.Layout) (c : R1cs) (w : Nat → UInt64) (y z : Nat)
    (j : Fin c.witnessWords) (hi : c.bitWords ≤ j.val) :
    word_to_F128 (componentWords s c w y z j) =
      readWitness s .word (64*c.bitWords + (j.val-c.bitWords)) y z (fun i ↦ word_to_F128 (w i)) := by
  rw [componentWords,ite_eq_right (Nat.not_lt.mpr hi),← localWord_eq]
  rfl

def columnRead (s : Standalone.Layout) (c : R1cs) (w : Nat → UInt64) (y z i : Nat) : F128 :=
  if i < 64*c.bitWords then bitEmbedding (localBit s w y z i)
  else F64_to_F128 (localWord s w y z i)

theorem source_column_view (c : R1cs) (layout : Standalone.Component)
    (same : NativeAgreement.layoutAgrees (.r1cs c) layout = true)
    (i : Nat) (bound : i < 64*c.bitWords+c.witnessWords-c.bitWords) :
    layout.viewAt i = if i < 64*c.bitWords then .bit else .word := by
  unfold NativeAgreement.layoutAgrees at same
  cases h : layout.booleanWords with
  | some n =>
    simp [h] at same
    have eq : n = c.bitWords := by grind
    simp [Standalone.Component.viewAt,h,eq]
  | none =>
    cases hv : layout.view with
    | bit =>
      simp [h,hv] at same
      have eq : c.bitWords = c.witnessWords := by grind
      have lt : i < 64*c.bitWords := by omega
      simp [Standalone.Component.viewAt,h,hv,lt]
    | word =>
      simp [h,hv] at same
      have eq : c.bitWords = 0 := by grind
      simp [Standalone.Component.viewAt,h,hv,eq]

/-- The native sparse matrix reads exactly the recovered virtual value at
each valid source index, including the mixed prefix/suffix transition. -/
theorem readNative_eq_columnRead (s : Standalone.Layout) (c : R1cs) (w : Nat → UInt64)
    (y z i : Nat) (size : c.bitWords ≤ c.witnessWords)
    (bound : i < 64*c.bitWords+c.witnessWords-c.bitWords) :
    readNative c.bitWords (componentWords s c w y z) i = columnRead s c w y z i := by
  by_cases bit : i < 64*c.bitWords
  · have h : i < 64*c.witnessWords := by omega
    have value := prefix_bit s c w y z ⟨i,h⟩ bit
    change physicalBit (componentWords s c w y z) i = _ at value
    simp [readNative,columnRead,bit,bitEmbedding_eval,value]
  · let j := c.bitWords+i-64*c.bitWords
    have hj : j < c.witnessWords := by dsimp [j]; omega
    have start : c.bitWords ≤ j := by dsimp [j]; omega
    have addr : 64*c.bitWords+(j-c.bitWords) = i := by dsimp [j]; omega
    have bound' : c.bitWords+i-64*c.bitWords < c.witnessWords := hj
    simp only [readNative,columnRead,bit,ite_false,dite_eq_left bound']
    change word_to_F128 (componentWords s c w y z ⟨j,hj⟩) = _
    rw [componentWords,ite_eq_right (Nat.not_lt.mpr start),addr]
    rfl

theorem native_gate_read {cfg : ProgramConfig} (s : Standalone.Layout) (c : R1cs) (dense : Nat → UInt64)
    (y z : Nat) (side : Fin 3) (r : Fin c.native.size) (valid : c.WellFormed cfg) :
    (c.nativeMatrix side).eval (componentFrame s c dense y z).toField r =
      (((c.native[r]).getD side {}).terms.toList.map (fun (i,coef) ↦
        coefficient coef * columnRead s c dense y z i)).sum +
        coefficient (((c.native[r]).getD side {}).constant) := by
  let f := (c.native[r]).getD side {}
  have terms : f.terms.toList.map (fun (i,v) ↦ coefficient v *
        readNative c.bitWords (componentWords s c dense y z) i) =
      f.terms.toList.map (fun (i,v) ↦ coefficient v * columnRead s c dense y z i) := by
    apply List.map_congr_left
    rintro ⟨i,coef⟩ member
    exact congrArg (fun x ↦ coefficient coef * x)
      (readNative_eq_columnRead s c dense y z i valid.2.2.2.1 (nativeRow_columns valid r side _ member))
  exact (nativeMatrix_eval_words c side (componentWords s c dense y z) r).trans
    (congrArg (fun vs : List F128 ↦ vs.sum + coefficient f.constant) terms)

/-- Every actual Boolean gate row is the sum of its sparse bit reads and its
affine constant over F2, on the same recovered frame as the native gate. -/
theorem boolean_gate_read {cfg : ProgramConfig} (s : Standalone.Layout) (c : R1cs)
    (dense : Nat → UInt64) (y z : Nat) (side : Fin 3) (r : Fin c.boolean.size)
    (valid : c.WellFormed cfg) :
    let form := (c.boolean[r]).getD side.val {}
    (c.booleanMatrix side.val).eval (componentFrame s c dense y z) r =
      (form.terms.toList.map (localBit s dense y z)).sum + form.affineConstant := by
  obtain ⟨_,_,_,size,_,rows,_,_⟩ := valid
  simp only [Array.all_eq_true',Bool.and_eq_true,beq_iff_eq] at rows
  have row := rows c.boolean[r] (Array.getElem_mem r.isLt)
  have hs : side.val < c.boolean[r].size := by rw [row.1]; exact side.isLt
  have good := row.2 (c.boolean[r][side.val]) (Array.getElem_mem hs)
  simp only [BitForm.valid,Array.all_eq_true',Bool.and_eq_true,decide_eq_true_eq] at good
  apply evalBitForm_read
  intro i member
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hs,Option.getD_some] at member
  have hi := (good i (Array.mem_toList_iff.mp member)).1
  refine ⟨⟨i, by omega⟩,rfl,prefix_bit s c dense y z _ hi⟩

end RCSModel.Soundness.Tiling
