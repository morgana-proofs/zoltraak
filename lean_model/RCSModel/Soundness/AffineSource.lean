module

public import RCSModel.Soundness.MatrixAction
public import RCSModel.Accumulator.Correctness

/-! The terminal witness term of the universal matrix sumcheck. Inactive
instances suppress the affine constant along with their witness values. -/

@[expose] public section
namespace RCSModel.Soundness.MatrixAction

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.Accumulator
open Accumulator.TensorSemantics RCSModel.VerifierProgramLogic

/-- Even entries are witness columns. The first odd entry is the affine
column and its value is the interpolated live-instance indicator. -/
def sourceTable (live : E) (read : Nat → E) (i : Nat) : E :=
  if i = 1 then live else if i%2 = 0 then read (i/2) else 0

theorem sourceTable_active (read : Nat → E) : sourceTable 1 read = augmented read := rfl

private theorem sum_pairs (n : Nat) (f : Nat → E) :
    (∑ i ∈ Finset.range (2*n), f i) = ∑ j ∈ Finset.range n, (f (2*j)+f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ,add_assoc]

private theorem even_source (a : E) (p : List E) (j : Nat) :
    eqIndex (a::p) (2*j) = (1+a)*eqIndex p j := by
  simp [eqIndex_eq_basis,basis,Nat.testBit_zero]

private theorem odd_source (a : E) (p : List E) (j : Nat) :
    eqIndex (a::p) (2*j+1) = a*eqIndex p j := by
  have div : (2*j+1)/2 = j := by omega
  simp [eqIndex_eq_basis,basis,Nat.testBit_zero,div]

/-- Exact value at every field challenge, with any proposed witness table
and any (possibly non-Boolean) value of the live-instance polynomial. -/
theorem source_mle (a : E) (p : List E) (live : E) (read : Nat → E) :
    (∑ i ∈ Finset.range (2^(1+p.length)), eqIndex (a::p) i * sourceTable live read i) =
    (1+a)*(∑ j ∈ Finset.range (2^p.length), eqIndex p j * read j) + a*eqIndex p 0*live := by
  rw [pow_add,pow_one,sum_pairs,Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have diff : 2*j ≠ 1 := by omega
    simp [even_source,sourceTable,diff,mul_assoc]
  · rw [Finset.sum_eq_single 0]
    · rw [odd_source]
      simp [sourceTable]
    · intro j _ h
      have diff : 2*j+1 ≠ 1 := by omega
      have odd : (2*j+1)%2 ≠ 0 := by omega
      simp only [sourceTable,diff,odd,ite_false,mul_zero]
    · simp

/-- A successful call to the real verifier contraction authenticates the
matrix and the witness at the two returned points with the exact source
polynomial above. This also gives the lengths needed for a cube argument. -/
theorem contract_terminal (s : Standalone.Layout) (g : GateResult) (q : TensorClaim)
    (r : LocalPoint) (w : E) (run : PossibleReturn (contract s g) (q,r,w)) :
    ∃ a : E, q.source = a :: r.a ∧ r.a.length = s.key.inputBits ∧
      r.z.length = s.key.componentBits ∧ r.y = g.instances ∧ q.sourceComponents = r.z ∧
      q.gateComponents = g.components ∧ q.operands = g.operands ∧
      PossibleReturn (sumcheck g.target 3 (List.replicate (1+s.key.inputBits+s.key.componentBits) none))
        (q.source ++ r.z, q.value *((1+a)*w+a*eqIndex r.a 0*s.support r.y r.z)) := by
  unfold contract at run
  simp only [possible_bind_iff] at run
  obtain ⟨⟨point,v⟩,rounds,matrix,_,wit,_,⟨⟩,checked,back⟩ := run
  have same := (possible_ret_iff _ _).mp back
  cases same
  have len := sumcheck_possible_length _ _ _ _ _ rounds
  simp only [List.length_replicate] at len
  obtain ⟨a,tail,rfl⟩ := List.exists_cons_of_ne_nil (show point ≠ [] by intro eq; simp [eq] at len; omega)
  have eq := (possible_require_iff _).mp checked
  dsimp only at eq ⊢
  refine ⟨a,?_,?_,?_,rfl,rfl,rfl,rfl,?_⟩
  · simp [Nat.add_comm 1 s.key.inputBits]
  · simp [Nat.add_comm 1 s.key.inputBits,List.length_cons] at len ⊢
    omega
  · simp [len]
  · rw [List.take_append_drop]
    convert rounds using 1
    simp only [Nat.add_comm 1 s.key.inputBits] at eq ⊢
    simp_all

end RCSModel.Soundness.MatrixAction
