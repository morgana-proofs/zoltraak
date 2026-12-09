module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree

/-!
# Word encoding

A witness is a vector of bits and a message is a tuple of 64-bit words.
`word_to_F128_injective` shows that comparing encoded port words distinguishes all messages.
-/

@[expose] public section

namespace RCSModel.R1CSKeccakPermCS

open Polynomial
noncomputable section

/-- The two moduli and the little-endian polynomial basis used by the Rust verifier. -/
def baseModulus : Polynomial (ZMod 2) := X ^ 64 + X ^ 4 + X ^ 3 + X + 1
abbrev F64 := AdjoinRoot baseModulus
def extensionModulus : Polynomial F64 := X ^ 2 + C (AdjoinRoot.root baseModulus) * X + 1
abbrev F128 := AdjoinRoot extensionModulus

def word_to_F64 (w : UInt64) : F64 :=
  ∑ i : Fin 64, if w.toBitVec.getLsb i then (AdjoinRoot.root baseModulus) ^ i.val else 0

def F64_to_F128 (w : F64) : F128 := AdjoinRoot.of extensionModulus w

def word_to_F128 (w : UInt64) : F128 :=
  F64_to_F128 (word_to_F64 w)

end

/-- Each position in a padded port message holds one F64 field element encoded as a 64-bit word. -/
abbrev Message (bus_words : ℕ) := Fin bus_words → UInt64
/-- Each position in a component's witness holds one F₂ field element encoded as a bit. -/
abbrev Frame (n_bits : ℕ) := Fin n_bits → ZMod 2

variable {n_bits : ℕ}

/-- Embed each witness bit as 0 or 1 in F128, preserving its column index. -/
noncomputable def Frame.toField (w : Frame n_bits) : Fin n_bits → F128 :=
  algebraMap (ZMod 2) F128 ∘ w

private theorem base_monic : baseModulus.Monic := by unfold baseModulus; monicity!
private theorem base_degree : baseModulus.natDegree = 64 := by unfold baseModulus; compute_degree!

private theorem extension_injective : Function.Injective F64_to_F128 := by
  let : Nontrivial F64 := (AdjoinRoot.nontrivial_iff_of_monic base_monic).2
    (natDegree_pos_iff_degree_pos.mp (by rw [base_degree]; decide))
  have monic : extensionModulus.Monic := by unfold extensionModulus; monicity!
  have deg : extensionModulus.natDegree = 2 := by unfold extensionModulus; compute_degree!
  exact AdjoinRoot.of.injective_of_monic_of_degree_pos monic
    (natDegree_pos_iff_degree_pos.mp (by rw [deg]; decide))

private theorem powers_independent : LinearIndependent (ZMod 2)
    (fun i : Fin 64 => AdjoinRoot.root baseModulus ^ i.val) := by
  let pb := AdjoinRoot.powerBasis' base_monic
  have dim : pb.dim = 64 := by simpa only [pb, AdjoinRoot.powerBasis'_dim] using base_degree
  let idx := finCongr dim.symm
  have powers : (fun i : Fin 64 => AdjoinRoot.root baseModulus ^ i.val) = pb.basis ∘ idx := by
    funext i
    rw [Function.comp_apply, pb.basis_eq_pow]
    simp only [pb, AdjoinRoot.powerBasis'_gen, idx, finCongr_apply, Fin.val_cast]
  rw [powers]
  exact pb.basis.linearIndependent.comp idx idx.injective

/-- Equality of the field values on a port row implies equality of its 64-bit words. -/
theorem word_to_F128_injective : Function.Injective word_to_F128 := by
  intro a b h
  let bit (w : UInt64) (i : Fin 64) : ZMod 2 := if w.toBitVec.getLsb i then 1 else 0
  have sums : (∑ i, bit a i • AdjoinRoot.root baseModulus ^ i.val) =
      ∑ i, bit b i • AdjoinRoot.root baseModulus ^ i.val := by
    simpa only [word_to_F64, bit, ite_smul, one_smul, zero_smul] using
      (extension_injective h : word_to_F64 a = word_to_F64 b)
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have eq := powers_independent.eq_coords_of_eq sums ⟨i, hi⟩
  change (if a.toBitVec.getLsbD i then (1 : ZMod 2) else 0) =
    (if b.toBitVec.getLsbD i then 1 else 0) at eq
  cases ha : a.toBitVec.getLsbD i <;> cases hb : b.toBitVec.getLsbD i <;> simp_all

end RCSModel.R1CSKeccakPermCS
