module

public import RCSModel.Accumulator.RomSpec

/-! Exact grouping of consecutive challenges in the pinned ROM certificate
calculus. The whole accumulator coefficient vector is one prover-move-free group. -/
@[expose] public section
namespace RCSModel.Accumulator.RomSpec

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier OracleComp
open scoped ENNReal

inductive SamplesOnly {α : Type} : VerifierProgram α → Prop
  | ret (a : α) : SamplesOnly (.ret a)
  | sample (k : E → VerifierProgram α) (all : ∀ r, SamplesOnly (k r)) : SamplesOnly (.sample k)

theorem SamplesOnly.bind {α β : Type} {program : VerifierProgram α} (only : SamplesOnly program)
    (f : α → VerifierProgram β) (all : ∀ a, SamplesOnly (f a)) : SamplesOnly (program >>= f) := by
  induction only with
  | ret a => exact all a
  | sample k _ ih => exact .sample _ ih

theorem SamplesOnly.noMove {α : Type} {program : VerifierProgram α} (only : SamplesOnly program)
    (history : List Ev) (next : VerifierProgram α) (after : program.after history = some next) :
    ¬next.IsMove := by
  induction history generalizing program with
  | nil =>
    simp only [VerifierProgram.after,Option.some.injEq] at after
    subst next
    cases only <;> simp [VerifierProgram.IsMove]
  | cons event rest ih =>
    cases only with
    | ret a => cases event <;> simp [VerifierProgram.after] at after
    | sample k all =>
      cases event <;> simp [VerifierProgram.after] at after
      exact ih (all _) after

def samplesFrom : Nat → List E → VerifierProgram (List E)
  | 0, bound => .ret bound
  | n+1, bound => .sample (fun r ↦ samplesFrom n (bound++[r]))

theorem samplesFrom_only (n : Nat) (bound : List E) : SamplesOnly (samplesFrom n bound) := by
  induction n generalizing bound with
  | zero => exact .ret bound
  | succ n ih => exact .sample _ (fun r ↦ ih _)

theorem samplesFrom_eq (n : Nat) (bound : List E) :
    samplesFrom n bound = (VerifierProgram.sampleChallenges n >>= fun values ↦ .ret (bound++values)) := by
  induction n generalizing bound with
  | zero => simp [samplesFrom,VerifierProgram.sampleChallenges]
  | succ n ih =>
    simp only [samplesFrom,VerifierProgram.sampleChallenges,VerifierProgram.sampleChallenge]
    simp only [Bind.bind,VerifierProgram.bind] at ih ⊢
    apply congrArg VerifierProgram.sample
    funext r
    rw [VerifierProgram.bind_assoc]
    simpa only [VerifierProgram.pure_eq,VerifierProgram.bind,List.append_assoc,List.singleton_append] using ih (bound++[r])

theorem prEvent_uniform_finCons {n : Nat} (p : (Fin (n+1) → E) → Prop) :
    Pr{let vector ← $ᵗ (Fin (n+1) → E)}[p vector] =
      Pr{let r ← $ᵗ E; let tail ← $ᵗ (Fin n → E)}[p (Fin.cons r tail)] := by
  apply (SampleableType.prEvent_uniformSample_pair_of_bijective
    (g := fun r tail ↦ Fin.cons r tail) ?_ p).symm
  constructor
  · intro a b equal
    rcases a with ⟨a,as⟩
    rcases b with ⟨b,bs⟩
    apply Prod.ext
    · simpa only [Function.uncurry_apply_pair,Fin.cons_zero] using congrFun equal 0
    · funext i
      simpa only [Function.uncurry_apply_pair,Fin.cons_succ] using congrFun equal i.succ
  · intro vector
    refine ⟨(vector 0,fun i ↦ vector i.succ),?_⟩
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- The exact compiler-calculus expectation equals VCVio's independent-vector
probability. Histories are irrelevant here because the predicate uses weights. -/
theorem escRet_samplesFrom (n : Nat) (bound : List E) (post : List E → Prop) (h₀ history : List Ev) :
    VerifierProgram.escRet (fun values _ ↦ post values) h₀ history (samplesFrom n bound) =
      Pr{let weights ← $ᵗ (Fin n → E)}[¬post (bound++List.ofFn weights)] := by
  classical
  induction n generalizing bound history with
  | zero =>
    by_cases hp : post bound <;> simp [VerifierProgram.escRet,samplesFrom,VerifierProgram.retExp,hp]
  | succ n ih =>
    rw [prEvent_uniform_finCons]
    simp only [VerifierProgram.escRet,samplesFrom,VerifierProgram.retExp]
    change (Fintype.card E : ENNReal)⁻¹ * ∑ r:E,
      VerifierProgram.escRet (fun values _ ↦ post values) h₀ (history++[Ev.sample r]) (samplesFrom n (bound++[r])) = _
    simp only [ih]
    have average := prEvent_bind_eq_sum_fintype ($ᵗ E)
      (fun r ↦ (fun tail : Fin n → E ↦ ¬post (bound++List.ofFn (Fin.cons r tail))) <$> ($ᵗ (Fin n → E)))
      (fun p : Prop ↦ p)
    simp only [map_bind,Functor.map_map] at average
    rw [average,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [SampleableType.prEvent_uniformSample_eq_singleton]
    apply congrArg ((Fintype.card E : ENNReal)⁻¹ * ·)
    simp only [prEvent_norm,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,List.append_assoc,List.singleton_append]

open TensorSemantics LeanVM.Protocol.KeccakGkr

/-- The entire initial coefficient group has escape at most 1/|E|, even though
it contains one coefficient per incoming scalar. The bound is not multiplied
by the number of claims. -/
noncomputable def batching_spec (s : Shape) (children : List FoldChild) (tensor keccak : List SparseEntry)
    (wrong : ∃ i, inputErrors s tensor keccak children i ≠ 0) :
    Spec (VerifierProgram.sampleChallenges (claimedValues children).length) (fun _ ↦ True)
      (fun weights _ ↦ weights.length = (claimedValues children).length ∧
        dot (claimedValues children) weights ≠ Cube.sum (max s.tensorBits matrixBits)
          (Cube.joint s children weights (evaluate tensor) (evaluate keccak)))
      (errE 2) (1/(Fintype.card E : ENNReal)) 0 := by
  classical
  let n := (claimedValues children).length
  let post := fun weights : List E ↦ weights.length = n ∧ dot (claimedValues children) weights ≠
    Cube.sum (max s.tensorBits matrixBits) (Cube.joint s children weights (evaluate tensor) (evaluate keccak))
  have small : 1/(Fintype.card E : ENNReal) < 1 := by
    rw [one_div,ENNReal.inv_lt_one]
    exact_mod_cast Fintype.one_lt_card (α := E)
  have escape : ∀ h₀, True → VerifierProgram.escRet (fun values _ ↦ post values) h₀ [] (samplesFrom n []) ≤
      1/(Fintype.card E : ENNReal) := by
    intro h₀ _
    rw [escRet_samplesFrom]
    have same : ∀ weights : Fin n → E, ¬post ([]++List.ofFn weights) ↔
        Batching.linear (inputErrors s tensor keccak children) weights = 0 := by
      intro weights
      simp only [post,List.nil_append,List.length_ofFn,true_and,not_not]
      rw [input_error_identity,sub_eq_zero]
    simp only [same]
    exact Batching.collision_probability_le _ _ wrong
  let core := Spec.ofNoMove (p := samplesFrom n []) (Pre := fun _ ↦ True)
    (Post := fun values _ ↦ post values) (εmax := errE 2) (T := 0)
    (fun {_ _ next} _ after ↦ (samplesFrom_only n []).noMove _ next after) small escape
  have program : samplesFrom n [] = VerifierProgram.sampleChallenges n := by
    rw [samplesFrom_eq]
    simp only [List.nil_append]
    exact VerifierProgram.bind_ret _
  exact (Spec.congr program core).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl

end RCSModel.Accumulator.RomSpec
end
