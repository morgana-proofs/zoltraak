module

public import RCSModel.Accumulator.PublicSpec

/-! A single accumulator certificate covers all public child records. Doom is
created at their public root precisely when an incoming scalar is false. -/
@[expose] public section
namespace RCSModel.Accumulator.PublicPrefix

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.KeccakGkr TensorSemantics RomSpec
open scoped ENNReal

def Wrong (s : Shape) (tensor keccak : List SparseEntry) (children : List FoldChild) : Prop :=
  ∃ i, inputErrors s tensor keccak children i ≠ 0

theorem lead_le_error : 1/(Fintype.card E : ENNReal) ≤ errE 2 := by
  simp only [errE,one_div]
  exact le_mul_of_one_le_left zero_le (by norm_num)

noncomputable def branchSpec (s : Shape) (tensor keccak : List SparseEntry) (children : List FoldChild) :
    Spec (decisionProgram s children tensor keccak) (fun _ ↦ Wrong s tensor keccak children)
      (fun b _ ↦ b = false) (errE 2) (1/(Fintype.card E : ENNReal)) 0 := by
  classical
  by_cases wrong : Wrong s tensor keccak children
  · exact (decision_spec s children tensor keccak wrong).mono
      (fun _ _ ↦ True.intro) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ h ↦ wrong h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

noncomputable def headerSpec (s : Shape) (tensor keccak : List SparseEntry) :=
  readSpec (reads_children s) (fun children _ ↦ Wrong s tensor keccak children)
    (errE 2) (1/(Fintype.card E : ENNReal)) lead_le_error

noncomputable def fullSpec (s : Shape) (tensor keccak : List SparseEntry) :=
  (headerSpec s tensor keccak).bind' (branchSpec s tensor keccak)

noncomputable def universalCertificate (s : Shape) (tensor keccak : List SparseEntry) :
    Cert (program s tensor keccak) :=
  ((fullSpec s tensor keccak).mono (fun _ (h:False) ↦ h.elim)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).toCert

theorem ReadTrace.reach {α : Type} {p : VerifierProgram α} {values : List E} {a : α}
    (trace : ReadTrace p values a) : p.Reachable (values.map Ev.read) := by
  have reached := trace.reach_bind VerifierProgram.ret
  rw [show (p >>= VerifierProgram.ret) = p from VerifierProgram.bind_ret p] at reached
  exact reached

/-- The child list may be chosen adaptively. The certificate itself and the
universal program remain fixed; only their seeded public root changes. -/
theorem universalCertificate_root (s : Shape) (tensor keccak : List SparseEntry) (children : List FoldChild)
    (bound : children.length < UInt64.size) (well : ∀ child ∈ children, child.WellFormed s)
    (wrong : Wrong s tensor keccak children) :
    (universalCertificate s tensor keccak).D (root s children) := by
  have trace := read_children s children bound well
  have hD : (headerSpec s tensor keccak).D [] (root s children) := by
    exact (readSpec_trace (reads_children s) _ _ _ lead_le_error trace []).mpr wrong
  exact Spec.bindD_at_ret (S := headerSpec s tensor keccak) (F := branchSpec s tensor keccak)
    (VerifierProgram.reach_nil_iff.mpr trace.reach) trace.after hD

theorem scalar_universal (s : Shape) (tensor keccak : List SparseEntry) : ScalarOnly (program s tensor keccak) :=
  (reads_children s).scalar.bind _ (fun children ↦ scalar_decision s children tensor keccak)

private theorem retSplit_read_nil {α : Type} (k : E → VerifierProgram α) :
    (VerifierProgram.read k).retSplit [] = none := by
  cases split : (VerifierProgram.read k).retSplit [] with
  | none => rfl
  | some result =>
    obtain ⟨empty,after⟩ := VerifierProgram.retSplit_eq_some_iff.mp split
    have first : result.2.1 = [] := (List.append_eq_nil_iff.mp empty.symm).1
    rw [first,VerifierProgram.after] at after
    cases Option.some.inj after

theorem universalCertificate_not_initial (s : Shape) (tensor keccak : List SparseEntry) :
    ¬(universalCertificate s tensor keccak).D [] := by
  change ¬Spec.bindD (headerSpec s tensor keccak) (branchSpec s tensor keccak) [] []
  have split : (readChildren s).retSplit [] = none := retSplit_read_nil _
  rw [Spec.bindD_none split]
  unfold headerSpec
  rw [readSpec_nil]
  exact not_false

theorem universalCertificate_error (s : Shape) (tensor keccak : List SparseEntry) (history : List Ev) :
    (2 : ENNReal)⁻¹ ^ min (grindBits history) 64 * (universalCertificate s tensor keccak).ε history ≤ errE 2 := by
  let S := (fullSpec s tensor keccak).mono (fun _ (h:False) ↦ h.elim)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  have initial : S.D [] [] → S.V [] [] ≤ errE 2 := fun impossible ↦
    False.elim (universalCertificate_not_initial s tensor keccak impossible)
  have bound := S.toCert_bound initial history
  by_cases reach : (program s tensor keccak).Reachable history
  · have zero := (scalar_universal s tensor keccak).grind_zero history reach
    simpa only [universalCertificate,zero,pow_zero,one_mul,Nat.min_eq_left (show 0 ≤ 64 by omega)] using bound
  · change ¬(readChildren s >>= fun children ↦ decisionProgram s children tensor keccak).Reachable history at reach
    simp only [universalCertificate,Spec.toCert_ε,reach,false_and,ite_false,mul_zero]
    exact (zero_le : (0:ENNReal) ≤ errE 2)

end RCSModel.Accumulator.PublicPrefix
end
