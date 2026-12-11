module

public import RCSModel.Soundness.TilingProtocol
public import RCSModel.Accumulator.RomSampling

/-! Endpoint batching has one unscaled ordinary claim and an independent coefficient for
each Keccak endpoint. A single wrong value has cancellation probability at most one over
the field cardinality, regardless of the number of endpoints. -/

@[expose] public section
namespace RCSModel.Soundness.Opening

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open RCSModel.Accumulator
open RCSModel.Standalone (LocalPoint)
open OracleComp
open scoped ENNReal

def assign (ends : List (LocalPoint × E)) (ws : List E) : List WeightedEndpoint :=
  List.zipWith (fun e w ↦ (e.1,e.2,w)) ends ws

/-- Reading one coefficient per endpoint has the exact instruction program of a single
vector draw followed by a pure zip. This preserves the order of transcript squeezes. -/
theorem endpoint_program (ends : List (LocalPoint × E)) :
    endpointSamples ends = (VerifierProgram.sampleChallenges ends.length >>= fun xs ↦
        VerifierProgram.ret (assign ends xs)) := by
  induction ends with
  | nil => rfl
  | cons e tail ih =>
    rcases e with ⟨p,v⟩
    rw [endpointSamples,List.mapM_cons]
    change _ = (VerifierProgram.sampleChallenges (tail.length+1) >>= _)
    rw [VerifierProgram.sampleChallenges]
    simp only [VerifierProgram.bind_eq,VerifierProgram.pure_eq,VerifierProgram.bind_assoc,
      VerifierProgram.ret_bind]
    apply congrArg (VerifierProgram.bind VerifierProgram.sampleChallenge)
    funext w
    change (endpointSamples tail).bind _ = _
    rw [ih]
    simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc,VerifierProgram.ret_bind]
    rfl

def endpointError (s : Standalone.Layout) (w : Nat → UInt64) (ends : List (LocalPoint × E))
    (i : Fin ends.length) : E :=
  ends[i].2 - endpointRead s w ends[i].1

def wrongRead (s : Standalone.Layout) (w : Nat → UInt64) (r : LocalPoint) (v : E)
    (ends : List (LocalPoint × E)) : Prop :=
  v ≠ ordinaryRead s w r ∨ ∃ i, endpointError s w ends i ≠ 0

private theorem weighted_sum (ends : List (LocalPoint × E)) (ws : Fin ends.length → E)
    (f : LocalPoint × E → E) :
    sumE ((assign ends (List.ofFn ws)).map fun (q,v,t) ↦ t*f (q,v)) =
      ∑ i : Fin ends.length, ws i * f ends[i] := by
  have items : ((assign ends (List.ofFn ws)).map fun (q,v,t) ↦ t*f (q,v)) =
      List.ofFn (fun i : Fin ends.length ↦ ws i * f ends[i]) := by
    apply List.ext_getElem
    · simp [assign]
    · intro i h₁ h₂
      simp only [assign,List.getElem_map,List.getElem_zipWith,List.getElem_ofFn]
      rfl
  rw [items,sumE,← List.sum_eq_foldl,List.sum_ofFn]

theorem batch_discrepancy (s : Standalone.Layout) (w : Nat → UInt64) (r : LocalPoint) (v : E)
    (ends : List (LocalPoint × E)) (ws : Fin ends.length → E) :
    let extra := assign ends (List.ofFn ws)
    target v extra - Cube.sum (s.header.wordBits.toNat+6) (summand s r extra w) =
      (v-ordinaryRead s w r) + Batching.linear (endpointError s w ends) ws := by
  dsimp only
  rw [tiled_target,target]
  have claims := weighted_sum ends ws (fun x ↦ x.2)
  have actual := weighted_sum ends ws (fun x ↦ endpointRead s w x.1)
  simp only [mul_comm] at claims
  simp only [← claims,← actual,Batching.linear,endpointError,mul_sub,Finset.sum_sub_distrib]
  ring

open Classical in
theorem batch_escape (s : Standalone.Layout) (w : Nat → UInt64) (r : LocalPoint) (v : E)
    (ends : List (LocalPoint × E)) (bad : wrongRead s w r v ends) :
    Pr{let ws ← $ᵗ (Fin ends.length → E)}[let e := assign ends (List.ofFn ws)
      target v e = Cube.sum (s.header.wordBits.toNat+6) (summand s r e w)] ≤
      1/(Fintype.card E : ℝ≥0∞) := by
  simp_rw [← sub_eq_zero (a := target _ _),batch_discrepancy]
  by_cases hi : ∃ i, endpointError s w ends i ≠ 0
  · exact Batching.affine_collision_probability_le _ _ _ hi
  · have zero : ∀ i, endpointError s w ends i = 0 := fun i ↦ by_contra fun h ↦ hi ⟨i,h⟩
    have no := sub_ne_zero.mpr (bad.resolve_right hi)
    simp only [Batching.linear,zero,mul_zero,Finset.sum_const_zero,add_zero,no,prEvent_false]
    exact zero_le

/-- Actual vector of transcript challenges, expressed in the pinned compiler's Spec calculus. -/
noncomputable def endpointsSpec (s : Standalone.Layout) (w : Nat → UInt64) (r : LocalPoint)
    (v : E) (ends : List (LocalPoint × E)) :
    Spec (endpointSamples ends) (fun _ ↦ wrongRead s w r v ends)
      (fun e _ ↦ target v e ≠ Cube.sum (s.header.wordBits.toNat+6) (summand s r e w))
      εmsg (1/(Fintype.card E : ℝ≥0∞)) 0 := by
  classical
  let post := fun ws ↦ target v (assign ends ws) ≠
    Cube.sum (s.header.wordBits.toNat+6) (summand s r (assign ends ws) w)
  have small : 1/(Fintype.card E : ℝ≥0∞) < 1 := by
    simpa using EndToEnd.Sound.div_card_lt_one (N := 1) (by decide)
  have escape h (bad : wrongRead s w r v ends) :
      VerifierProgram.escRet (fun ws _ ↦ post ws) h [] (RomSpec.samplesFrom ends.length []) ≤
        1/(Fintype.card E : ℝ≥0∞) := by
    rw [RomSpec.escRet_samplesFrom]
    simpa only [post,List.nil_append,not_not] using batch_escape s w r v ends bad
  have start := Spec.ofNoMove (εmax := εmsg) (T := 0)
    (fun {_ _ next} _ after ↦ (RomSpec.samplesFrom_only ends.length []).noMove _ next after) small escape
  have eq : RomSpec.samplesFrom ends.length [] = VerifierProgram.sampleChallenges ends.length := by
    rw [RomSpec.samplesFrom_eq]
    simp only [List.nil_append]
    exact VerifierProgram.bind_ret _
  rw [endpoint_program]
  refine ((start.congr eq).mono (fun _ hp ↦ hp) (fun _ _ hp ↦ hp) le_rfl (by simp) le_rfl).bind'
    (fun ws ↦ ?_)
  exact Spec.ret (Post := fun e _ ↦ target v e ≠
    Cube.sum (s.header.wordBits.toNat+6) (summand s r e w)) (assign ends ws)

end RCSModel.Soundness.Opening
end
