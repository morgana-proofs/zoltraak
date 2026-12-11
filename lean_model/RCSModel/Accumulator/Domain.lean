module

public import RCSModel.Accumulator.Application

/-! Quantitative accumulator bounds on an arbitrary allowed input domain.
The domain restricts only the adversary's outputs and the budget quantifiers;
no runtime bytes, seed serialization, proof parser or verifier program change. -/
@[expose] public section
namespace RCSModel.Accumulator.Domain

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Rom LeanVM.Protocol.KeccakGkr LeanVM.Rpm OracleComp OracleSpec
open PublicPrefix RomSpec TensorSemantics
open scoped ENNReal

def Inputs (s : Shape) (allowed : Children s → Prop) := { children : Children s // allowed children }

noncomputable def seeds (s : Shape) (allowed : Children s → Prop) : Seeds (Inputs s allowed) where
  seed := fun x => (FoldSeed.seeds s).seed x.val
  root := fun x => (FoldSeed.seeds s).root x.val
  offs := (FoldSeed.seeds s).offs
  refs := fun x => (FoldSeed.seeds s).refs x.val
  cap0 := fun x => (FoldSeed.seeds s).cap0 x.val
  inj := fun H injective left right answers answers' first second equal =>
    Subtype.ext ((FoldSeed.seeds s).inj H injective left.val right.val answers answers' first second equal)

noncomputable def verifier (s : Shape) (tensor keccak : List SparseEntry) (allowed : Children s → Prop)
    (z : Inputs s allowed × Proof) : OracleComp KeccakCalls Bool :=
  NativeRom.verifier s tensor keccak (z.1.val,z.2)

noncomputable def relabeledVerifier (s : Shape) (tensor keccak : List SparseEntry) (allowed : Children s → Prop)
    (z : Inputs s allowed × Proof) : OracleComp KeccakCalls Bool :=
  simulateQ SeedPermutation.queries (verifier s tensor keccak allowed z)

theorem fail_iff (s : Shape) (allowed : Children s → Prop) (log : Log) :
    Fail (seeds s allowed) log ↔ Fail (FoldSeed.seeds s) log := Iff.rfl

theorem relabeled_soundness (s : Shape) (tensor keccak : List SparseEntry) (allowed : Children s → Prop)
    (adversary : OracleComp KeccakCalls (Inputs s allowed × Proof)) (QA : Nat)
    (hA : IsTotalQueryBound adversary QA) (QV : Nat)
    (hV : ∀ z, IsTotalQueryBound (relabeledVerifier s tensor keccak allowed z) QV) :
    Pr{let result ← romExperiment adversary (relabeledVerifier s tensor keccak allowed)}[
      result.1.2 = true ∧ Wrong s tensor keccak result.1.1.1.val.val] ≤
      (QA+QV : Nat)*(errE 2+failBound (FoldSeed.seeds s) (QA+QV)) := by
  let P := PublicPrefix.program s tensor keccak
  let C := universalCertificate s tensor keccak
  let σ := seeds s allowed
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
    (pot_logStepBelow C σ (universalCertificate_error s tensor keccak) _)
    (pot_nil C.D σ P) adversary (relabeledVerifier s tensor keccak allowed) QA QV hA hV le_rfl
    (fun z _ => Wrong s tensor keccak z.1.val.val) ?_
  intro z present accepted wrong
  by_cases failed : Fail σ z.2
  · simp only [pot,failed,ite_true,le_refl]
  · have fresh : ¬ Fail (FoldSeed.seeds s) z.2 := fun h => failed ((fail_iff s allowed z.2).mpr h)
    have compiled := NativeRom.compiler_accepts_of_noFail s tensor keccak (z.1.1.1.val,z.1.1.2) z.2 fresh
      (NativeRom.accepted_from_log adversary (relabeledVerifier s tensor keccak allowed) z present accepted)
    have doomed := universal_doomed s tensor keccak (FoldSeed.seeds s) (fun _ => rfl)
      (z.1.1.1.val,z.1.1.2) (cacheOf z.2) compiled wrong
    exact final_ineq C failed (scalar_universal s tensor keccak).rowsFit local_lt
      (root_ok s tensor keccak z.1.1.1.val.val z.1.1.1.val.property.1 z.1.1.1.val.property.2)
      compiled not_false doomed

/-- The verifier budgets range only over the permitted child lists. -/
theorem native_soundness (s : Shape) (tensor keccak : List SparseEntry) (allowed : Children s → Prop)
    (adversary : OracleComp KeccakCalls (Inputs s allowed × Proof)) (QA : Nat)
    (hA : IsTotalQueryBound adversary QA) (QV : Nat)
    (hV : ∀ z, IsTotalQueryBound (verifier s tensor keccak allowed z) QV) :
    Pr{let result ← romExperiment adversary (verifier s tensor keccak allowed)}[
      result.1.2 = true ∧ Wrong s tensor keccak result.1.1.1.val.val] ≤
      (QA+QV : Nat)*(errE 2+failBound (FoldSeed.seeds s) (QA+QV)) := by
  rw [← SeedPermutation.experiment_relabel adversary (verifier s tensor keccak allowed)
    (fun result => result.2 = true ∧ Wrong s tensor keccak result.1.1.val.val)]
  exact relabeled_soundness s tensor keccak allowed (simulateQ SeedPermutation.queries adversary) QA
    (NativeRom.relabel_bound adversary QA hA) QV (fun z => NativeRom.relabel_bound _ QV (hV z))

theorem shared_permutation_soundness (s : Shape) (tensor keccak : List SparseEntry) (allowed : Children s → Prop)
    (adversary : OracleComp Common.RandomPermutationOracles (Inputs s allowed × Proof)) (QA : Nat)
    (hA : Common.QueryCostAtMost adversary Common.permutationCallCost QA) (QV QP : Nat)
    (hV : ∀ z, IsTotalQueryBound (verifier s tensor keccak allowed z) QV)
    (hP : ∀ z, Common.QueryCostAtMost (verifier s tensor keccak allowed z) hashBlocks QP) :
    Pr{let result ← runAdversaryThen adversary (verifier s tensor keccak allowed)}[
      result.1.2 = true ∧ Wrong s tensor keccak result.1.1.1.val.val] ≤
      (QA+QV : Nat)*(errE 2+failBound (FoldSeed.seeds s) (QA+QV)) + rpmError (QA+QP) := by
  let event := fun result : (Inputs s allowed × Proof) × Bool =>
    result.2 = true ∧ Wrong s tensor keccak result.1.1.val.val
  obtain ⟨deterministic,bounded,transfer⟩ := rpmRun_le_det hA (verifier s tensor keccak allowed) event
  obtain ⟨ideal,ideal_bound,compared⟩ := detRun_le_rom deterministic (verifier s tensor keccak allowed)
    (fun z => NativeRom.native_verifier_duplex s tensor keccak (z.1.val,z.2)) bounded hP event
  rw [romStep_eq,prEvent_map] at compared
  exact transfer.trans (compared.trans (add_le_add
    (native_soundness s tensor keccak allowed ideal QA ideal_bound QV hV) le_rfl))

noncomputable def keyVerifier (key : Standalone.Key) (allowed : Children key.toShape → Prop)
    (z : Inputs key.toShape allowed × Proof) : OracleComp KeccakCalls Bool :=
  NativeRom.keyVerifier key (z.1.val,z.2)

/-- Prepared-key soundness with budgets needed only on the allowed domain.
This is the quantitative form for a fixed or bounded recursion fan-in. -/
theorem key_shared_permutation_soundness (key : Standalone.Key) (valid : key.admissible = true)
    (allowed : Children key.toShape → Prop)
    (adversary : OracleComp Common.RandomPermutationOracles (Inputs key.toShape allowed × Proof))
    (QA : Nat) (hA : Common.QueryCostAtMost adversary Common.permutationCallCost QA) (QV QP : Nat)
    (hV : ∀ z, IsTotalQueryBound (keyVerifier key allowed z) QV)
    (hP : ∀ z, Common.QueryCostAtMost (keyVerifier key allowed z) hashBlocks QP) :
    Pr{let result ← runAdversaryThen adversary (keyVerifier key allowed)}[
      result.1.2 = true ∧ NativeRom.KeyWrong key result.1.1.1.val.val] ≤
      (QA+QV : Nat)*(errE 2+failBound (FoldSeed.seeds key.toShape) (QA+QV)) + rpmError (QA+QP) := by
  have programs : keyVerifier key allowed = verifier key.toShape (programEntries key)
      RCSModel.Soundness.KeccakMatrix.entries allowed := by
    funext z
    exact NativeRom.keyVerifier_eq key valid (z.1.val,z.2)
  have event : (fun result : ((Inputs key.toShape allowed × Proof) × Bool) × PermutationTranscript =>
      result.1.2 = true ∧ NativeRom.KeyWrong key result.1.1.1.val.val) =
      (fun result => result.1.2 = true ∧ Wrong key.toShape (programEntries key)
        RCSModel.Soundness.KeccakMatrix.entries result.1.1.1.val.val) := by
    funext result
    exact propext (and_congr Iff.rfl (NativeRom.keyWrong_iff key valid _ result.1.1.1.val.property.2))
  change prEvent ((fun result => result.1.2 = true ∧ NativeRom.KeyWrong key result.1.1.1.val.val) <$>
    runAdversaryThen adversary (keyVerifier key allowed)) ≤ _
  rw [programs] at hV hP ⊢
  rw [event]
  exact shared_permutation_soundness key.toShape (programEntries key) RCSModel.Soundness.KeccakMatrix.entries
    allowed adversary QA hA QV QP hV hP

/-- Inputs of fan-in at most `limit`. This bound only changes a public input
type; no verifier or transcript operation is added. -/
def BoundedFanIn (s : Shape) (limit : Nat) := Inputs s (fun children => children.val.length ≤ limit)

/-- Exact fan-in, useful for benchmarking and two-to-one recursion. -/
def FixedFanIn (s : Shape) (count : Nat) := Inputs s (fun children => children.val.length = count)

theorem bounded_fanIn_soundness (s : Shape) (tensor keccak : List SparseEntry) (limit : Nat)
    (adversary : OracleComp Common.RandomPermutationOracles (BoundedFanIn s limit × Proof)) (QA : Nat)
    (hA : Common.QueryCostAtMost adversary Common.permutationCallCost QA) (QV QP : Nat)
    (hV : ∀ z, IsTotalQueryBound (verifier s tensor keccak (fun cs => cs.val.length ≤ limit) z) QV)
    (hP : ∀ z, Common.QueryCostAtMost (verifier s tensor keccak (fun cs => cs.val.length ≤ limit) z) hashBlocks QP) :
    Pr{let result ← runAdversaryThen adversary (verifier s tensor keccak (fun cs => cs.val.length ≤ limit))}[
      result.1.2 = true ∧ Wrong s tensor keccak result.1.1.1.val.val] ≤
      (QA+QV : Nat)*(errE 2+failBound (FoldSeed.seeds s) (QA+QV)) + rpmError (QA+QP) :=
  shared_permutation_soundness s tensor keccak _ adversary QA hA QV QP hV hP

theorem fixed_fanIn_soundness (s : Shape) (tensor keccak : List SparseEntry) (count : Nat)
    (adversary : OracleComp Common.RandomPermutationOracles (FixedFanIn s count × Proof)) (QA : Nat)
    (hA : Common.QueryCostAtMost adversary Common.permutationCallCost QA) (QV QP : Nat)
    (hV : ∀ z, IsTotalQueryBound (verifier s tensor keccak (fun cs => cs.val.length = count) z) QV)
    (hP : ∀ z, Common.QueryCostAtMost (verifier s tensor keccak (fun cs => cs.val.length = count) z) hashBlocks QP) :
    Pr{let result ← runAdversaryThen adversary (verifier s tensor keccak (fun cs => cs.val.length = count))}[
      result.1.2 = true ∧ Wrong s tensor keccak result.1.1.1.val.val] ≤
      (QA+QV : Nat)*(errE 2+failBound (FoldSeed.seeds s) (QA+QV)) + rpmError (QA+QP) :=
  shared_permutation_soundness s tensor keccak _ adversary QA hA QV QP hV hP

end RCSModel.Accumulator.Domain
end
