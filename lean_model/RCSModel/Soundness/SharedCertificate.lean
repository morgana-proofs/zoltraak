module

public import RCSModel.Soundness.SharedMessages

/-! Adaptive certificate for the entire deployed shared-round component:
all actual scalar messages, the common grind, one draw, frozen claims and the
native coordinate update. Real gate/χ families supply the honest polynomials. -/
@[expose] public section
namespace RCSModel.Soundness.SharedCertificate

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone RCSModel.VerifierProgramLogic SharedChallenge SharedStep SharedMessages
open scoped ENNReal

abbrev Indices (state : RoundState) (chi : Option (E × Option E)) := Fin (descriptors state chi).length

def descriptor (state : RoundState) (chi : Option (E × Option E)) (i : Indices state chi) : Descriptor :=
  (descriptors state chi).getD i.val (.inactive,0)

noncomputable def reported (state : RoundState) (chi : Option (E × Option E))
    (data : List (List E) × List E) (i : Indices state chi) : Polynomial E :=
  (replies state chi data).getD i.val 0

def Alive {β : Type} (state : RoundState) (chi : Option (E × Option E))
    (honest : β → Indices state chi → Polynomial E) (carry : β → Prop) (candidate : β) : Prop :=
  (∀ i, Relation (descriptor state chi i).1 (descriptor state chi i).2 (honest candidate i)) ∧ carry candidate

def Next {β : Type} (state : RoundState) (chi : Option (E × Option E))
    (data : List (List E) × List E) (honest : β → Indices state chi → Polynomial E)
    (carry : β → Prop) (r : E) (candidate : β) : Prop :=
  (∀ i, (reported state chi data i).eval r = (honest candidate i).eval r) ∧ carry candidate

/-- The one-step postcondition retains the exact actual received messages,
with their real native state update. No unused axis receives a fake fold. -/
def Post {β : Type} (C : List Ev → Set β) (state : RoundState) (chi : Option (E × Option E))
    (honest : β → Indices state chi → Polynomial E) (carry : β → Prop)
    (result : (E × E) × RoundState) (history : List Ev) : Prop :=
  ∃ data, PossibleReturn (readPhase state chi) data ∧
    result.1.2 = polyEval data.2 result.1.1 ∧ result.2 = update state data.1 result.1.1 ∧
      Doomed C (Next state chi data honest carry result.1.1) history

/-- Full local certificate for the native shared round. The honest-degree
premise is supplied by the concrete gate, product and native Keccak families;
there is one local escape of 3/|E| for the entire conjunction. -/
noncomputable def specification {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε T : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L) (state : RoundState) (chi : Option (E × Option E))
    (honest : β → Indices state chi → Polynomial E) (carry : β → Prop)
    (degree : ∀ candidate i, (honest candidate i).natDegree ≤ 3)
    (budget : (2 : ENNReal)⁻¹ ^ grindingBits 3 * ((L : ENNReal)*errE 3+T) ≤ ε) :
    Spec ((commonRound chi).run state) (Doomed C (Alive state chi honest carry))
      (Post C state chi honest carry) ε
      (parserLead (readPhase state chi) (if grindingBits 3 = 0 then (L : ENNReal)*errE 3+T else 0)) T := by
  classical
  let lead : ENNReal := if grindingBits 3 = 0 then (L : ENNReal)*errE 3+T else 0
  have lead_bound : lead ≤ ε := by
    by_cases zero : grindingBits 3 = 0
    · simpa only [lead,zero,ite_true,pow_zero,one_mul] using budget
    · simp only [lead,zero,ite_false]
      exact zero_le
  apply Spec.congr (commonRound_eq state chi).symm
  unfold program
  refine (parserSpecification stable (Alive state chi honest carry) lead_bound (readPhase_reads state chi)).bind'
    fun data => ?_
  by_cases actual : PossibleReturn (readPhase state chi) data
  · have valid := metadata state chi data actual
    have decoded : ∀ i, Relation (descriptor state chi i).1 (descriptor state chi i).2 (reported state chi data i) :=
      fun i => (get_metadata valid i.val i.isLt).1
    have reported_degree : ∀ i, (reported state chi data i).natDegree ≤ 3 :=
      fun i => (get_metadata valid i.val i.isLt).2
    refine (doomGrind (T := (L : ENNReal)*errE 3+T) stable (Alive state chi honest carry)
      (PossibleReturn (readPhase state chi) data) (grindingBits 3) budget).bind' fun _ => ?_
    refine ((SharedChallenge.specification stable size carry (fun i => (descriptor state chi i).1)
      (fun i => (descriptor state chi i).2) (reported state chi data) honest decoded reported_degree degree).mono
      (fun _ before => before.2) (fun _ _ h => h) le_rfl le_rfl le_rfl).bind' fun r => ?_
    exact (Spec.ret ((r,polyEval data.2 r),update state data.1 r)).mono
      (fun _ doom => ⟨data,actual,rfl,rfl,doom⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ before => actual before.1) (fun _ _ h => h) le_rfl zero_le le_rfl

end RCSModel.Soundness.SharedCertificate
end
