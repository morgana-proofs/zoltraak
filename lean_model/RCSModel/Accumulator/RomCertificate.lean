module

public import RCSModel.Accumulator.RomSampling

/-! An actual pinned verifier-program certificate for fixed accumulator child
records, including the whole batching group and the actual matrix decisions. -/
@[expose] public section
namespace RCSModel.Accumulator.RomSpec

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr TensorSemantics
open scoped ENNReal

def pairValid (tensor keccak : List SparseEntry) (pair : MatrixPair) : Prop :=
  pair.tensor.value = evaluate tensor pair.tensor.point ∧ pair.keccakValue = evaluate keccak pair.keccakPoint

noncomputable def tailProgram (s : Shape) (children : List FoldChild) (weights : List E)
    (tensor keccak : List SparseEntry) : VerifierProgram Bool := do
  let (point,claimed) ← sumcheck (dot (claimedValues children) weights) 3
    (List.replicate (max s.tensorBits matrixBits) none)
  let vt ← VerifierProgram.readScalar
  let vk ← VerifierProgram.readScalar
  VerifierProgram.require (claimed = terminalValue s children weights point vt vk)
  return decide (vt = evaluate tensor (point.take s.tensorBits) ∧ vk = evaluate keccak (point.take matrixBits))

noncomputable def tail_spec (s : Shape) (children : List FoldChild) (weights : List E)
    (tensor keccak : List SparseEntry) :
    Spec (tailProgram s children weights tensor keccak)
      (fun _ ↦ dot (claimedValues children) weights ≠ Cube.sum (max s.tensorBits matrixBits)
        (Cube.joint s children weights (evaluate tensor) (evaluate keccak)))
      (fun b _ ↦ b = false) (errE 2) 0 0 := by
  classical
  let f := Cube.joint s children weights (evaluate tensor) (evaluate keccak)
  let n := max s.tensorBits matrixBits
  refine (sumcheck_spec (joint_quadratic s children weights tensor keccak).presentation n _).bind' fun result ↦ ?_
  let W := result.1.length = n ∧ result.2 ≠ f result.1
  let read : Spec VerifierProgram.readScalar (fun _ ↦ W) (fun _ _ ↦ W) (errE 2) 0 0 :=
    Spec.readE (fun _ _ h ↦ h) zero_le
  refine read.bind' fun vt ↦ read.bind' fun vk ↦ ?_
  let good := vt = evaluate tensor (result.1.take s.tensorBits) ∧ vk = evaluate keccak (result.1.take matrixBits)
  have checked : Spec (VerifierProgram.require (result.2 = terminalValue s children weights result.1 vt vk))
      (fun _ ↦ W) (fun _ _ ↦ ¬good) (errE 2) 0 0 := Spec.require (fun _ h check valid ↦ by
        apply h.2
        simpa only [f,Cube.joint,valid.1,valid.2] using check)
  refine checked.bind' fun _ ↦ ?_
  exact (Spec.ret (decide good)).mono (fun _ h ↦ by simp only [h,decide_false])
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

private theorem count_values (children : List FoldChild) (initial : Nat) :
    children.foldl (fun n c ↦ n+c.arity) initial = initial+(claimedValues children).length := by
  induction children generalizing initial with
  | nil => simp [claimedValues]
  | cons child rest ih =>
    simp only [List.foldl_cons,ih,claimedValues,List.flatMap_cons,List.length_append,FoldChild.values_length]
    omega

noncomputable def decisionProgram (s : Shape) (children : List FoldChild) (tensor keccak : List SparseEntry) :
    VerifierProgram Bool := by
  classical
  exact foldProgram s children >>= fun pair ↦ .ret (decide (pairValid tensor keccak pair))

theorem decisionProgram_eq (s : Shape) (children : List FoldChild) (tensor keccak : List SparseEntry) :
    decisionProgram s children tensor keccak = (do
      VerifierProgram.require (children ≠ [] ∧ ∀ child ∈ children, child.WellFormed s)
      let weights ← VerifierProgram.sampleChallenges (claimedValues children).length
      tailProgram s children weights tensor keccak) := by
  classical
  simp only [decisionProgram,foldProgram,count_values,zero_add,tailProgram,claimedValues,
    Bind.bind,VerifierProgram.bind_assoc,VerifierProgram.bind,VerifierProgram.pure_eq,pairValid]
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext _
  congr 1
  funext _
  exact congrArg VerifierProgram.ret (decide_eq_decide.mpr Iff.rfl)

/-- A full fixed-record certificate with lead one inverse field size for all
initial coefficients and two inverse field sizes at each later message. -/
noncomputable def decision_spec (s : Shape) (children : List FoldChild) (tensor keccak : List SparseEntry)
    (wrong : ∃ i, inputErrors s tensor keccak children i ≠ 0) :
    Spec (decisionProgram s children tensor keccak) (fun _ ↦ True) (fun b _ ↦ b = false)
      (errE 2) (1/(Fintype.card E : ENNReal)) 0 := by
  classical
  rw [decisionProgram_eq]
  refine (Spec.require (fun _ (_:True) _ ↦ True.intro) :
    Spec (VerifierProgram.require (children ≠ [] ∧ ∀ child ∈ children, child.WellFormed s))
      (fun _ ↦ True) (fun _ _ ↦ True) (errE 2)
      (1/(Fintype.card E : ENNReal)) (1/(Fintype.card E : ENNReal))).bind' fun _ ↦ ?_
  refine (batching_spec s children tensor keccak wrong).bind' fun weights ↦ ?_
  exact (tail_spec s children weights tensor keccak).mono
    (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

noncomputable def certificate (s : Shape) (children : List FoldChild) (tensor keccak : List SparseEntry)
    (wrong : ∃ i, inputErrors s tensor keccak children i ≠ 0) :
    Cert (decisionProgram s children tensor keccak) :=
  ((decision_spec s children tensor keccak wrong).mono
    (fun _ (h:False) ↦ h.elim) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).toCert

theorem certificate_root (s : Shape) (children : List FoldChild) (tensor keccak : List SparseEntry)
    (wrong : ∃ i, inputErrors s tensor keccak children i ≠ 0) :
    (certificate s children tensor keccak wrong).D [] :=
  (decision_spec s children tensor keccak wrong).start_D [] trivial

end RCSModel.Accumulator.RomSpec
end
