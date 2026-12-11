module

public import RCSModel.Soundness.KeccakReplaySteps

/-! The pack and wire loops replay the same scalar messages, grinds and
challenges, including the ordinary rounds coupled into the base. Every
completed χ round supplies the eleven coordinates needed by the next one. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakReplay

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open RCSModel.Standalone KeccakCoupled

theorem liftAny {α : Type} (p : VerifierProgram α) : Replays (liftM p) :=
  Replays.lift p fun _ _ ↦ trivial

theorem flushReplays (cs : List Coordinate) : Replays (flush cs) := by
  induction cs with
  | nil => exact Replays.pure _ trivial
  | cons c cs ih =>
    simp only [flush,List.forIn_cons,bind_assoc,pure_bind]
    exact (common none).bind fun _ _ ↦ ih

theorem draw (coupled first wire : Bool) (v : E) (factor : Option E) :
    Replays (drawChi coupled first wire v factor) := by
  unfold drawChi
  split
  · exact (liftAny _).bind fun p _ ↦ (liftAny _).bind fun r _ ↦ Replays.pure _ trivial
  · cases wire with
    | false => simp only [Bool.false_eq_true,ite_false]; exact common _
    | true =>
      intro π s t result s' t' h
      let coords := s.pending.takeWhile (fun c ↦ c.axis != .row)
      let prog := flush coords >>= fun _ ↦ commonRound (some (v,factor))
      have eqs (st : RoundState) (field : st.pending=s.pending) :
          ((do
            if true then
              let state : RoundState ← get
              for _ in state.pending.takeWhile (fun c ↦ c.axis != .row) do
                let _ ← commonRound none
            commonRound (some (v,factor))) : Checks (E × E)).run st = prog.run st := by
        simp only [coords,prog,flush,ite_true,StateT.run_bind,StateT.run_get,pure_bind,field]
      rw [eqs s rfl] at h
      rw [eqs (native s) rfl]
      exact ((flushReplays coords).bind fun _ _ ↦ common _) π _ _ _ _ _ h

theorem iterateReplays {α : Type} (f : α → E → Checks (E × E)) (ok : ∀ a v, Replays (f a v))
    (xs : List α) (v : E) (pre : List E) :
    Replays (iterate f xs v pre) (fun out ↦ out.2.length=pre.length+xs.length) := by
  induction xs generalizing v pre with
  | nil => exact Replays.pure _ (by simp)
  | cons a xs ih =>
    simp only [iterate,List.forIn_cons,bind_assoc,pure_bind]
    refine (ok a v).bind fun r _ ↦ ?_
    simpa only [iterate,List.length_append,List.length_singleton,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_assoc,Nat.add_comm 1] using
      ih r.2 (pre++[r.1])

private theorem terminal (c : ChiClaim) (width : c.output.length=11) (xi : E) (pack wire : List E)
    (point : wire.length=11) (v : E) :
    Replays (KeccakTerminal.nativeTerminal c xi pack wire v) (fun out ↦ out.output.length=11) := by
  unfold KeccakTerminal.nativeTerminal
  exact (liftAny _).bind fun _ _ ↦ (liftAny _).bind fun _ _ ↦ (liftAny _).bind fun _ _ ↦
    (project c width wire point).bind fun _ _ ↦ (liftAny _).bind fun _ _ ↦
    (liftAny _).bind fun _ _ ↦ (liftAny _).bind fun _ _ ↦ Replays.pure _ point

theorem chi (count depth : Nat) (coupled : Bool) (c : ChiClaim) (width : c.output.length=11) :
    Replays (chiRound count depth coupled c) (fun out ↦ out.output.length=11) := by
  rw [KeccakProduct.chiRound_eq]
  refine (liftAny (KeccakProduct.program count depth c)).bind fun res _ ↦ ?_
  let A := fun (e : E × Nat) v ↦ drawChi coupled (e.2 == 0) false v (some e.1)
  let B := fun (_ : Nat) v ↦ drawChi coupled false true v none
  change Replays (do
    let x ← iterate A c.pack.zipIdx res.2 []
    let y ← iterate B (List.range 11) x.1 []
    KeccakTerminal.nativeTerminal c res.1 x.2 y.2 y.1) _
  refine (iterateReplays A (fun e v ↦ draw coupled (e.2 == 0) false v (some e.1)) _ _ _).bind fun x _ ↦ ?_
  refine (iterateReplays B (fun _ v ↦ draw coupled false true v none) _ _ _).bind fun y size ↦ ?_
  exact terminal c width res.1 x.2 y.2 (by simpa using size) y.1

end RCSModel.Soundness.KeccakReplay
end
