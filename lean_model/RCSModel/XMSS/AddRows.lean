module

public import RCSModel.XMSS.LoopRows
public import RCSModel.Recursive.Arithmetic

/-! Interpret the actual sparse Boolean carry rows without assuming their generator. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def xorForm (a b : BitForm) : BitForm := ⟨a.constant ^^ b.constant, a.terms ++ b.terms⟩

theorem evalBitForm_xor {wires} (a b : BitForm) (frame : Frame wires) :
    evalBitForm (xorForm a b) frame = evalBitForm a frame + evalBitForm b frame := by
  have constants : (if a.constant ^^ b.constant then (1 : ZMod 2) else 0) =
      (if a.constant then 1 else 0) + (if b.constant then 1 else 0) :=
    bitField_xor a.constant b.constant
  dsimp only [evalBitForm, xorForm, BitForm.linear, BitForm.affineConstant]
  simp only [Array.toList_append, List.count_append, Nat.cast_add, add_mul, Finset.sum_add_distrib]
  rw [constants]
  ring

theorem evalBitForm_zero {wires} (frame : Frame wires) : evalBitForm {} frame = 0 := by
  simp [evalBitForm, BitForm.linear, BitForm.affineConstant]

/-- Equality modulo two on the finite union of supports suffices for all bit columns. -/
def sameForm (a b : BitForm) : Bool :=
  (a.constant == b.constant) && (a.terms ++ b.terms).all (fun column =>
    a.terms.toList.count column % 2 == b.terms.toList.count column % 2)

theorem sameForm_eval {wires} (a b : BitForm) (valid : sameForm a b = true)
    (frame : Frame wires) : evalBitForm a frame = evalBitForm b frame := by
  simp only [sameForm, Bool.and_eq_true, beq_iff_eq, Array.all_eq_true'] at valid
  have coefficients (column : Nat) : a.linear column = b.linear column := by
    have parity : a.terms.toList.count column % 2 = b.terms.toList.count column % 2 := by
      by_cases member : column ∈ (a.terms ++ b.terms).toList
      · exact valid.2 column (by simpa using member)
      · have absent := member
        simp only [Array.toList_append, List.mem_append, not_or] at absent
        simp [List.count_eq_zero.mpr absent.1, List.count_eq_zero.mpr absent.2]
    unfold BitForm.linear
    rw [← ZMod.natCast_mod (a.terms.toList.count column) 2,
      ← ZMod.natCast_mod (b.terms.toList.count column) 2, parity]
  simp only [evalBitForm, coefficients, BitForm.affineConstant, valid.1]

def sameRow (actual expected : Array BitForm) : Bool :=
  #[0,1,2].all fun side => sameForm (actual.getD side {}) (expected.getD side {})

/-- The normalized carry forms need no materialized carry witnesses. -/
def carryForm (width : Nat) (a b s : Nat → BitForm) (i : Nat) : BitForm :=
  if i < width then xorForm (xorForm (a i) (b i)) (s i) else {}

def addRow (width : Nat) (a b s : Nat → BitForm) (row : Fin (width+1)) : Array BitForm :=
  if row.val = 0 then #[{}, {}, carryForm width a b s 0]
  else
    let i := row.val-1
    let c := carryForm width a b s i
    #[xorForm (a i) c, xorForm (b i) c,
      xorForm (carryForm width a b s (i+1)) c]

/-- A row certificate transfers the equation of the actual extracted matrix. -/
theorem sameRow_equation (component : R1cs) (row : Fin component.boolean.size)
    (expected : Array BitForm) (valid : sameRow component.boolean[row] expected = true)
    (frame : Frame (64*component.witnessWords))
    (holds : (component.toConcrete bus).boolean.Holds frame) :
    evalBitForm (expected.getD 0 {}) frame * evalBitForm (expected.getD 1 {}) frame =
      evalBitForm (expected.getD 2 {}) frame := by
  have equation := congrFun holds row
  change evalBitForm ((component.boolean[row.val]).getD 0 {}) frame *
    evalBitForm ((component.boolean[row.val]).getD 1 {}) frame =
    evalBitForm ((component.boolean[row.val]).getD 2 {}) frame at equation
  change sameRow component.boolean[row.val] expected = true at valid
  have sides : ∀ side ∈ #[0,1,2],
      sameForm ((component.boolean[row.val]).getD side {}) (expected.getD side {}) = true := by
    simpa only [sameRow, Array.all_eq_true'] using valid
  rw [sameForm_eval _ _ (sides 0 (by simp)) frame,
    sameForm_eval _ _ (sides 1 (by simp)) frame,
    sameForm_eval _ _ (sides 2 (by simp)) frame] at equation
  exact equation

/-- The formal carry word evaluates to the actual XOR carry recovered from operands. -/
theorem carryForm_eval {wires width a b s} (af bf sf : Nat → BitForm) (frame : Frame wires)
    (ha : ∀ i < width, evalBitForm (af i) frame = bitField (a.testBit i))
    (hb : ∀ i < width, evalBitForm (bf i) frame = bitField (b.testBit i))
    (hs : ∀ i < width, evalBitForm (sf i) frame = bitField (s.testBit i)) (i : Nat) :
    evalBitForm (carryForm width af bf sf i) frame =
      bitField (Arithmetic.carry width a b s i) := by
  by_cases inside : i < width
  · simp only [carryForm, inside, ↓reduceIte, evalBitForm_xor,
      ha i inside, hb i inside, hs i inside, ← bitField_xor]
    simp [Arithmetic.carry, inside]
  · simp [carryForm, inside, evalBitForm_zero, Arithmetic.carry, bitField]

/-- Every checked sparse carry row yields the Nat-level addition relation. -/
theorem addRows_interpret {wires width a b s} (positive : 0 < width)
    (af bf sf : Nat → BitForm) (frame : Frame wires)
    (ha : ∀ i < width, evalBitForm (af i) frame = bitField (a.testBit i))
    (hb : ∀ i < width, evalBitForm (bf i) frame = bitField (b.testBit i))
    (hs : ∀ i < width, evalBitForm (sf i) frame = bitField (s.testBit i))
    (rows : ∀ row : Fin (width+1),
      let forms := addRow width af bf sf row
      evalBitForm (forms.getD 0 {}) frame * evalBitForm (forms.getD 1 {}) frame =
        evalBitForm (forms.getD 2 {}) frame) : Arithmetic.AddRows width a b s := by
  have carries := carryForm_eval af bf sf frame ha hb hs
  constructor
  · have equation := rows ⟨0, by omega⟩
    change evalBitForm {} frame * evalBitForm {} frame =
      evalBitForm (carryForm width af bf sf 0) frame at equation
    rw [evalBitForm_zero, zero_mul, carries] at equation
    exact (bitField_inj _ _).mp equation.symm
  · intro i bound
    have equation := rows ⟨i+1, by omega⟩
    have shape : addRow width af bf sf ⟨i+1, by omega⟩ =
        #[xorForm (af i) (carryForm width af bf sf i),
          xorForm (bf i) (carryForm width af bf sf i),
          xorForm (carryForm width af bf sf (i+1)) (carryForm width af bf sf i)] := by
      simp [addRow]
    rw [shape] at equation
    change evalBitForm (xorForm (af i) (carryForm width af bf sf i)) frame *
      evalBitForm (xorForm (bf i) (carryForm width af bf sf i)) frame =
      evalBitForm (xorForm (carryForm width af bf sf (i+1)) (carryForm width af bf sf i)) frame at equation
    simp only [evalBitForm_xor, carries, ha i bound, hb i bound, ← bitField_xor] at equation
    exact (bit_product_iff _ _ _).mp equation

/-- Sparse row interpretation followed by the generic no-overflow addition theorem. -/
theorem addRows_sum {wires width a b s} (positive : 0 < width)
    (af bf sf : Nat → BitForm) (frame : Frame wires)
    (ha : ∀ i < width, evalBitForm (af i) frame = bitField (a.testBit i))
    (hb : ∀ i < width, evalBitForm (bf i) frame = bitField (b.testBit i))
    (hs : ∀ i < width, evalBitForm (sf i) frame = bitField (s.testBit i))
    (rows : ∀ row : Fin (width+1),
      let forms := addRow width af bf sf row
      evalBitForm (forms.getD 0 {}) frame * evalBitForm (forms.getD 1 {}) frame =
        evalBitForm (forms.getD 2 {}) frame)
    (aBound : a < 2^width) (bBound : b < 2^width) (sBound : s < 2^width) : a+b=s :=
  Arithmetic.sum_of_rows aBound bBound sBound
    (addRows_interpret positive af bf sf frame ha hb hs rows)

end RCSModel.XMSS.Production
