module

public import RCSModel.Soundness.SharedRound
public import RCSModel.Soundness.KeccakPacking
public import RCSModel.Accumulator.PublicSpec

/-! One adaptive challenge for all already-read gate, bus and χ messages.
Known equality factors and inactive claims have explicit semantics. The local
escape depends on the largest degree, not on the number of batched claims. -/
@[expose] public section
namespace RCSModel.Soundness.SharedChallenge

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open Finset Polynomial
open scoped ENNReal

inductive Mode where
  | inactive
  | plain
  | equality (factor : E)

/-- An inactive claim is checked as a constant; it is not subjected to a
fictitious extra Boolean variable. -/
def Relation (mode : Mode) (claim : E) (polynomial : Polynomial E) : Prop :=
  match mode with
  | .inactive => claim = polynomial.eval 0
  | .plain => RoundSplit none claim (polynomial.eval 0) (polynomial.eval 1)
  | .equality factor => RoundSplit (some factor) claim (polynomial.eval 0) (polynomial.eval 1)

theorem relation_of_evals (mode : Mode) (claim : E) (left right : Polynomial E)
    (valid : Relation mode claim left) (zero : left.eval 0 = right.eval 0) (one : left.eval 1 = right.eval 1) :
    Relation mode claim right := by
  cases mode <;> simp only [Relation,zero,one] at valid ⊢ <;> exact valid

open RCSModel.VerifierProgramLogic

theorem inactive_decoded (claim : E) : Relation .inactive claim (Polynomial.C claim) := by
  simp [Relation]

/-- Ordinary active messages use exactly the decoder in commonRound. -/
theorem plain_decoded (claim : E) (message : List E)
    (read : PossibleReturn (Standalone.polynomial claim 3) message) :
    Relation .plain claim (listPoly message) ∧ (listPoly message).natDegree ≤ 3 := by
  have encoded := SharedRound.decoded 3 (by norm_num) claim message read
  exact ⟨by simpa only [Relation,RoundSplit,eval_listPoly] using encoded.2,encoded.1⟩

/-- Both native χ encodings have a bounded degree and the exact Boolean or
known-equality split. This holds for every possible received coefficient list. -/
theorem chi_decoded (count : Nat) (enough : 2 ≤ count) (claim : E) (mode : Option E) (message : List E)
    (read : PossibleReturn (sumcheckRoundPoly count claim mode) message) :
    message.length = count ∧ (listPoly message).natDegree ≤ count-1 ∧
      Relation (mode.elim Mode.plain Mode.equality) claim (listPoly message) := by
  cases mode with
  | none =>
    unfold sumcheckRoundPoly at read
    simp only [possible_bind_iff] at read
    obtain ⟨constant,_,tail,received,⟨⟩,_,last⟩ := read
    have equal := (possible_ret_iff _ _).mp last
    subst message
    have length := SharedRound.read_length _ _ received
    have total : (constant::(claim+sumE tail)::tail).length = count := by simp [length]; omega
    refine ⟨total,(natDegree_listPoly _).trans (by omega),?_⟩
    simpa only [Relation,Option.elim_none,eval_listPoly] using split_none constant claim tail
  | some factor =>
    unfold sumcheckRoundPoly at read
    simp only [possible_bind_iff] at read
    obtain ⟨tail,received,⟨⟩,_,last⟩ := read
    have equal := (possible_ret_iff _ _).mp last
    subst message
    have length := SharedRound.read_length _ _ received
    have total : ((claim+factor*sumE tail)::tail).length = count := by simp [length]; omega
    refine ⟨total,(natDegree_listPoly _).trans (by omega),?_⟩
    simpa only [Relation,Option.elim_some,eval_listPoly] using split_some factor claim tail

/-- Any false conjunction repairs only on the roots of one distinct
polynomial; adding other active or frozen claims does not multiply the bound. -/
theorem escape {ι : Type} [Finite ι] (degree : Nat) (reported : ι → Polynomial E)
    (honest : ι → Polynomial E) (reportedDegree : ∀ i, (reported i).natDegree ≤ degree)
    (honestDegree : ∀ i, (honest i).natDegree ≤ degree)
    (different : ¬∀ r i, (reported i).eval r = (honest i).eval r) :
    avgE (fun r => indE (∀ i, (reported i).eval r = (honest i).eval r)) ≤ errE degree := by
  classical
  have distinct : ∃ i, reported i ≠ honest i := by
    by_contra none
    have equal : ∀ i, reported i = honest i := by simpa using none
    exact different (fun r i => by rw [equal i])
  obtain ⟨i,distinct⟩ := distinct
  exact (avgE_mono fun r => indE_mono fun all => all i).trans
    (sz_escape distinct (reportedDegree i) (honestDegree i))

/-- A genuine pinned verifier-program certificate for the common draw. Its
messages are parameters here because every message was sent before this draw.
The per-message decoder and real sumcheck families supply the premises. -/
noncomputable def specification {β ι : Type} [Finite β] [Finite ι]
    {C : List Ev → Set β} {L degree : Nat} {ε T : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L) (carry : β → Prop)
    (mode : ι → Mode) (claims : ι → E) (reported : ι → Polynomial E) (honest : β → ι → Polynomial E)
    (decoded : ∀ i, Relation (mode i) (claims i) (reported i))
    (reportedDegree : ∀ i, (reported i).natDegree ≤ degree)
    (honestDegree : ∀ candidate i, (honest candidate i).natDegree ≤ degree) :
    Spec VerifierProgram.sampleChallenge
      (Doomed C (fun candidate => (∀ i, Relation (mode i) (claims i) (honest candidate i)) ∧ carry candidate))
      (fun r h => Doomed C (fun candidate =>
        (∀ i, (reported i).eval r = (honest candidate i).eval r) ∧ carry candidate) h)
      ε ((L : ENNReal)*errE degree+T) T := by
  refine (doomSample stable size (fun candidate =>
    (∀ r i, (reported i).eval r = (honest candidate i).eval r) ∧ carry candidate)
    (fun r candidate => (∀ i, (reported i).eval r = (honest candidate i).eval r) ∧ carry candidate)
    (errE degree) (fun candidate wrong => ?_)).mono ?_ (fun _ _ h => h) le_rfl le_rfl le_rfl
  · by_cases kept : carry candidate
    · apply (avgE_mono fun r => indE_mono fun all => all.1).trans
      exact escape degree reported (honest candidate) reportedDegree (honestDegree candidate)
        (fun all => wrong ⟨all,kept⟩)
    · exact (avgE_mono fun r => indE_mono (q := False) fun all => kept all.2).trans
        ((avgE_le_of_le fun r => (indE_of_not not_false).le).trans zero_le)
  · intro h doomed
    exact doomed.mono fun candidate ⟨all,kept⟩ =>
      ⟨fun i => relation_of_evals (mode i) (claims i) (reported i) (honest candidate i)
        (decoded i) (all 0 i) (all 1 i),kept⟩

/-- A straight-line scalar parser preserves doom and records its real return
property. This is used before the common draw, when all coefficients have
already been sent but no challenge has been sampled. -/
noncomputable def readOnly_specification {α β : Type} {C : List Ev → Set β} {ε T : ENNReal}
    (stable : Stable C) (alive : β → Prop) (budget : T ≤ ε) {program : VerifierProgram α}
    (reads : RCSModel.Accumulator.PublicPrefix.ReadsOnly program) :
    Spec program (Doomed C alive)
      (fun value h => PossibleReturn program value ∧ Doomed C alive h) ε T T := by
  induction reads with
  | ret value =>
    exact (Spec.ret value).mono (fun h doom => ⟨.ret value,doom⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  | read k all ih =>
    refine ((doomRead stable alive budget).bind' fun x => (ih x).mono (fun _ h => h)
      (fun value h result => ⟨.read x result.1,result.2⟩) le_rfl le_rfl le_rfl).mono
        (fun _ h => h) (fun _ _ h => h) le_rfl zero_le le_rfl

/-- A nonempty scalar parser starts at a prover-message boundary. -/
noncomputable def initialRead {α β : Type} {C : List Ev → Set β} {ε T : ENNReal}
    (stable : Stable C) (A : β → Prop) (budget : T ≤ ε) {k : E → VerifierProgram α}
    (reads : RCSModel.Accumulator.PublicPrefix.ReadsOnly (.read k)) :
    Spec (.read k) (Doomed C A)
      (fun out h ↦ PossibleReturn (.read k) out ∧ Doomed C A h) ε 0 T := by
  cases reads with
  | read _ tail =>
    exact (doomRead stable A budget).bind' fun x ↦ (readOnly_specification stable A budget (tail x)).mono
      (fun _ h ↦ h) (fun _ _ out ↦ ⟨.read x out.1,out.2⟩) le_rfl le_rfl le_rfl

/-- A prover read starts a fresh message boundary. A parser that returns
immediately inherits the allowance of the next phase. -/
def parserLead {α : Type} (p : VerifierProgram α) (tail : ENNReal) : ENNReal :=
  match p with | .read _ => 0 | _ => tail

noncomputable def parserSpecification {α β : Type} {C : List Ev → Set β} {ε T : ENNReal}
    (stable : Stable C) (alive : β → Prop) (budget : T ≤ ε) {p : VerifierProgram α}
    (reads : RCSModel.Accumulator.PublicPrefix.ReadsOnly p) :
    Spec p (Doomed C alive) (fun v h ↦ PossibleReturn p v ∧ Doomed C alive h) ε (parserLead p T) T := by
  cases reads with
  | ret v => exact readOnly_specification stable alive budget (.ret v)
  | read k all => exact initialRead stable alive budget (.read k all)

end RCSModel.Soundness.SharedChallenge
end
