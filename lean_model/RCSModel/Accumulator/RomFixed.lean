module

public import RCSModel.Accumulator.ScalarProgram
public import RCSModel.Accumulator.Oracle
public import LeanVM.Protocol.Compile.Rom.Sound

/-! Fixed-record accumulator soundness under the pinned independent H/F random
function model. This theorem does not replace the exact shared-permutation game:
adaptive child selection and shared-hash/permutation transport remain separate. -/
@[expose] public section
namespace RCSModel.Accumulator.RomSpec

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Rom LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.KeccakGkr TensorSemantics OracleComp
open scoped ENNReal

attribute [local irreducible] instFintypeDigest instFintypeKState

theorem certificate_error (s : Shape) (children : List FoldChild) (tensor keccak : List SparseEntry)
    (wrong : ∃ i, inputErrors s tensor keccak children i ≠ 0) (history : List Ev) :
    (2 : ENNReal)⁻¹ ^ min (grindBits history) 64 * (certificate s children tensor keccak wrong).ε history ≤ errE 2 := by
  let S := (decision_spec s children tensor keccak wrong).mono
    (fun _ (h:False) ↦ h.elim) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  have initial : S.D [] [] → S.V [] [] ≤ errE 2 := by
    intro _
    apply ((decision_spec s children tensor keccak wrong).start_V [] trivial).trans
    simp only [errE,one_div]
    exact le_mul_of_one_le_left zero_le (by norm_num)
  have bound := S.toCert_bound initial history
  by_cases reach : (decisionProgram s children tensor keccak).Reachable history
  · have zero := (scalar_decision s children tensor keccak).grind_zero history reach
    simpa only [certificate,zero,Nat.min_self,pow_zero,one_mul,Nat.min_eq_left (show 0 ≤ 64 by omega)] using bound
  · simp only [certificate,Spec.toCert_ε,reach,false_and,ite_false,mul_zero]
    exact zero_le

/-- For fixed records the initial empty boundary is already doomed whenever
one incoming scalar is false. The digest may still be chosen adaptively. -/
theorem certificate_doomed (s : Shape) (children : List FoldChild) (tensor keccak : List SparseEntry)
    (wrong : ∃ i, inputErrors s tensor keccak children i ≠ 0)
    (z : Digest256 × Proof) (cache : KeccakCalls.QueryCache) :
    Doomed (certificate s children tensor keccak wrong) (RCSModel.Soundness.digestSeeds s.programId) z cache := by
  refine ⟨[],List.nil_prefix,?_,True.intro,certificate_root s children tensor keccak wrong⟩
  exact Nat.zero_le _

/-- A genuine compiler ROM bound for the full accumulator program with fixed
children, for adversarially chosen seeding digest and proof. It uses the pinned
independent random-function H/F model; it is not a shared random-permutation
claim. The two transport obligations are stated in the module documentation. -/
theorem fixed_records_rom_soundness (s : Shape) (children : List FoldChild) (tensor keccak : List SparseEntry)
    (wrong : ∃ i, inputErrors s tensor keccak children i ≠ 0)
    (adversary : OracleComp KeccakCalls (Digest256 × Proof)) (QA : Nat) (hA : IsTotalQueryBound adversary QA)
    (QV : Nat) (hV : ∀ z, IsTotalQueryBound
      (verifierFam (RCSModel.Soundness.digestSeeds s.programId) (decisionProgram s children tensor keccak) z) QV) :
    Pr{let result ← (romExperiment adversary
      (verifierFam (RCSModel.Soundness.digestSeeds s.programId) (decisionProgram s children tensor keccak)))}[result.1.2 = true] ≤
      (QA+QV : Nat) * (errE 2+failBound (RCSModel.Soundness.digestSeeds s.programId) (QA+QV)) := by
  have root : ∀ d, RootOk (decisionProgram s children tensor keccak)
      ((RCSModel.Soundness.digestSeeds s.programId).root d) := by
    intro d
    refine ⟨VerifierProgram.Reachable.nil,True.intro,rfl,rfl,?_⟩
    change ((decisionProgram s children tensor keccak).after []).isSome = true
    rw [VerifierProgram.after]
    rfl
  have bound := romSound_of_imp (decisionProgram s children tensor keccak)
    (certificate s children tensor keccak wrong) (RCSModel.Soundness.digestSeeds s.programId) root
    (scalar_decision s children tensor keccak).rowsFit (errE 2)
    (certificate_error s children tensor keccak wrong) adversary QA hA QV hV
    (fun _ _ ↦ True) (fun z cache _ _ ↦ certificate_doomed s children tensor keccak wrong z cache)
  simpa only [and_true] using bound

end RCSModel.Accumulator.RomSpec
end
