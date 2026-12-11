module

public import RCSModel.Accumulator.DuplexTransport
public import LeanVM.Protocol.Compile.Rom.Step
public import LeanVM.Protocol.Compile.Rom.Final

/-! Quantitative ROM soundness with adaptive child selection, actual record
hashing, native seed-lane order, native scalar proof bytes and exact EOF.
H and F remain independent random functions in this module. -/
@[expose] public section
namespace RCSModel.Accumulator.NativeRom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Rom LeanVM.Protocol.KeccakGkr OracleComp OracleSpec PublicPrefix RomSpec TensorSemantics
open scoped ENNReal

noncomputable def verifier (s : Shape) (tensor keccak : List SparseEntry) (z : Children s × Proof) :
    OracleComp KeccakCalls Bool :=
  verifierComp (FoldSeed.native s z.1.val) (decisionProgram s z.1.val tensor keccak) z.2

noncomputable def relabeledVerifier (s : Shape) (tensor keccak : List SparseEntry) (z : Children s × Proof) :
    OracleComp KeccakCalls Bool := simulateQ SeedPermutation.queries (verifier s tensor keccak z)

theorem relabel_bound {α : Type} (program : OracleComp KeccakCalls α) (n : Nat)
    (bound : IsTotalQueryBound program n) : IsTotalQueryBound (simulateQ SeedPermutation.queries program) n := by
  apply bound.simulateQ_of_step
  intro query
  cases query <;> simp [SeedPermutation.queries,callKeccak256,callKeccakF1600,
    IsTotalQueryBound]

/-- A generic accepted computation is accepted with every query answered by
its final lazy-oracle log. This retains the adversary's warm cache. -/
theorem accepted_from_log {α : Type} (A : OracleComp KeccakCalls α) (V : α → OracleComp KeccakCalls Bool)
    (z : (α × Bool) × Log) (present : z ∈ support (logExperiment A V)) (accepted : z.1.2 = true) :
    simulateQ (fun query => match query with
      | .inl bytes => lookH z.2 bytes
      | .inr state => lookF z.2 state) (V z.1.1) = some true := by
  have h := (simulateQ_look_of_mem_support _ [] z present).2 z.2 (List.prefix_refl _)
  rw [simulateQ_bind] at h
  obtain ⟨a,_,h⟩ := Option.bind_eq_some_iff.mp h
  rw [simulateQ_map] at h
  obtain ⟨b,verdict,equal⟩ := Option.map_eq_some_iff.mp h
  rw [← equal] at accepted ⊢
  rw [← accepted]
  have lookup : lookImpl z.2 = (fun query => match query with
      | .inl bytes => lookH z.2 bytes
      | .inr state => lookF z.2 state) := by
    funext query
    cases query <;> rfl
  simpa only [lookup] using verdict

theorem compiler_accepts_of_noFail (s : Shape) (tensor keccak : List SparseEntry)
    (z : Children s × Proof) (log : Log) (safe : ¬ Fail (FoldSeed.seeds s) log)
    (accepted : simulateQ (fun query => match query with
      | .inl bytes => lookH log bytes
      | .inr state => lookF log state) (relabeledVerifier s tensor keccak z) = some true) :
    verify (lookH log) (lookF log) ((FoldSeed.seeds s).seed z.1)
      (nodeAt (PublicPrefix.program s tensor keccak) ((FoldSeed.seeds s).root z.1)) z.2 = some true := by
  have reduced := nodeAt_root s tensor keccak z.1.val z.1.property.1 z.1.property.2
  have seed_eq : (FoldSeed.seeds s).seed z.1 = FoldSeed.relabeled s z.1.val := rfl
  have root_eq : (FoldSeed.seeds s).root z.1 = PublicPrefix.root s z.1.val := rfl
  rw [seed_eq,root_eq,reduced]
  change verify (lookH log) (lookF log) (FoldSeed.relabeled s z.1.val)
    (decisionProgram s z.1.val tensor keccak) z.2 = some true
  rw [← SeedPermutation.verify_transport_native (lookH log) (lookF log)
    (SeedPermutation.nonzero_of_noFail (FoldSeed.seeds s) log safe) s z.1.val _
    (scalar_decision s z.1.val tensor keccak)]
  unfold relabeledVerifier at accepted
  rw [← QueryImpl.simulateQ_compose] at accepted
  rw [verifier,simulateQ_verify] at accepted
  have hash_eq : implH ((fun query => match query with
      | .inl bytes => lookH log bytes
      | .inr state => lookF log state) ∘ₛ SeedPermutation.queries) = lookH log := by
    funext bytes
    simp [LeanVM.Protocol.Compile.Rom.implH,QueryImpl.compose,SeedPermutation.queries,
      callKeccak256]
  have function_eq : implF ((fun query => match query with
      | .inl bytes => lookH log bytes
      | .inr state => lookF log state) ∘ₛ SeedPermutation.queries) =
        (fun state => lookF log (SeedPermutation.input state)) := by
    funext state
    simp [LeanVM.Protocol.Compile.Rom.implF,QueryImpl.compose,SeedPermutation.queries,
      callKeccakF1600]
  rw [hash_eq,function_eq] at accepted
  exact accepted

theorem relabeled_soundness (s : Shape) (tensor keccak : List SparseEntry)
    (adversary : OracleComp KeccakCalls (Children s × Proof)) (QA : Nat) (hA : IsTotalQueryBound adversary QA)
    (QV : Nat) (hV : ∀ z, IsTotalQueryBound (relabeledVerifier s tensor keccak z) QV) :
    Pr{let result ← romExperiment adversary (relabeledVerifier s tensor keccak)}[
      result.1.2 = true ∧ Wrong s tensor keccak result.1.1.1.val] ≤
        (QA+QV : Nat)*(errE 2+failBound (FoldSeed.seeds s) (QA+QV)) := by
  let P := PublicPrefix.program s tensor keccak
  let C := universalCertificate s tensor keccak
  let seeds := FoldSeed.seeds s
  have error_lt : errE 2 < 1 := by
    rw [errE,card_E,← div_eq_mul_inv]
    rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num
  have local_lt : ∀ h, grindBits h = 0 → C.ε h < 1 := by
    intro h zero
    have bound := universalCertificate_error s tensor keccak h
    rw [zero,Nat.zero_min,pow_zero,one_mul] at bound
    exact bound.trans_lt error_lt
  refine prEvent_romExperiment_le_of_logFreshStepBelow (QA+QV)
    (pot_logStepBelow C seeds (universalCertificate_error s tensor keccak) _)
    (pot_nil C.D seeds P) adversary (relabeledVerifier s tensor keccak) QA QV hA hV le_rfl
    (fun z _ => Wrong s tensor keccak z.1.val) ?_
  intro z present accepted wrong
  by_cases failed : Fail seeds z.2
  · simp only [pot,failed,ite_true,le_refl]
  · have compiled := compiler_accepts_of_noFail s tensor keccak z.1.1 z.2 failed
      (accepted_from_log adversary (relabeledVerifier s tensor keccak) z present accepted)
    have doomed := universal_doomed s tensor keccak seeds (fun _ => rfl) z.1.1 (cacheOf z.2) compiled wrong
    exact final_ineq C failed (scalar_universal s tensor keccak).rowsFit local_lt
      (root_ok s tensor keccak z.1.1.1.val z.1.1.1.property.1 z.1.1.1.property.2) compiled not_false doomed

/-- Relabeling an entire joint experiment preserves its accepted/wrong event.
The adversary may adaptively query both independent oracles before selecting
all child records. The final cache need not have been empty between stages. -/
theorem experiment_relabel (s : Shape) (tensor keccak : List SparseEntry)
    (adversary : OracleComp KeccakCalls (Children s × Proof)) :
    Pr{let result ← (romExperiment (simulateQ SeedPermutation.queries adversary)
      (relabeledVerifier s tensor keccak))}[
      result.1.2 = true ∧ Wrong s tensor keccak result.1.1.1.val] =
    Pr{let result ← romExperiment adversary (verifier s tensor keccak)}[
      result.1.2 = true ∧ Wrong s tensor keccak result.1.1.1.val] := by
  let program := adversary >>= fun z => (z,·) <$> verifier s tensor keccak z
  have transport := SeedPermutation.evalDist_run program ∅
  have event := transport.prEvent_eq (fun result => result.1.2 = true ∧ Wrong s tensor keccak result.1.1.1.val)
  simpa only [program,romExperiment,simulateQ_bind,simulateQ_map,SeedPermutation.cache_empty,
    relabeledVerifier,prEvent_map,Prod.map,id_eq] using event

/-- Native adaptive-record accumulator soundness in the independent-H/F random
function model. Native seed encoding, proof parsing, and exact EOF are used.
No caller-supplied seed binding, fixed child list or matrix-degree hypothesis
is present. The shared random-permutation model is a separate transport. -/
theorem native_adaptive_rom_soundness (s : Shape) (tensor keccak : List SparseEntry)
    (adversary : OracleComp KeccakCalls (Children s × Proof)) (QA : Nat) (hA : IsTotalQueryBound adversary QA)
    (QV : Nat) (hV : ∀ z, IsTotalQueryBound (verifier s tensor keccak z) QV) :
    Pr{let result ← romExperiment adversary (verifier s tensor keccak)}[
      result.1.2 = true ∧ Wrong s tensor keccak result.1.1.1.val] ≤
        (QA+QV : Nat)*(errE 2+failBound (FoldSeed.seeds s) (QA+QV)) := by
  rw [← experiment_relabel s tensor keccak adversary]
  exact relabeled_soundness s tensor keccak (simulateQ SeedPermutation.queries adversary) QA
    (relabel_bound adversary QA hA) QV (fun z => relabel_bound _ QV (hV z))

end RCSModel.Accumulator.NativeRom
end
