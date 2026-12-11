module

public import RCSModel.Soundness.SharedChallenge

/-! The actual shared-round instruction schedule, factored into a scalar-only
message phase, one common grind and draw, and the deterministic state update. -/
@[expose] public section
namespace RCSModel.Soundness.SharedStep

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open RCSModel.Standalone RCSModel.Accumulator.PublicPrefix
open RCSModel.VerifierProgramLogic

def liveFlags (state : RoundState) : List Bool :=
  state.pending.head?.elim [false,false,false] (fun coord => [coord.gate,coord.gate,coord.product])

def messages (pairs : List (Bool × E)) : VerifierProgram (List (List E)) :=
  pairs.mapM fun (live,claim) => if live then polynomial claim 3 else pure []

def chiRead : Option (E × Option E) → VerifierProgram (List E)
  | none => pure []
  | some (claim,none) => polynomial claim 3
  | some (claim,some factor) => do
    let tail ← VerifierProgram.readScalars 2
    return (claim+factor*sumE tail)::tail

def readPhase (state : RoundState) (chi : Option (E × Option E)) : VerifierProgram (List (List E) × List E) := do
  let ordinary ← messages ((liveFlags state).zip state.target)
  let chi ← chiRead chi
  return (ordinary,chi)

def update (state : RoundState) (messages : List (List E)) (challenge : E) : RoundState :=
  match state.pending.head? with
  | none => state
  | some next =>
    let target := (messages.zip state.target).map fun (p,v) => if p.isEmpty then v else polyEval p challenge
    let state := {state with pending := state.pending.drop 1,target}
    match next.axis with
    | .instance => {state with high := state.high++[challenge]}
    | .component => {state with components := state.components++[challenge]}
    | .row => {state with rows := state.rows++[challenge]}

def program (state : RoundState) (chi : Option (E × Option E)) :
    VerifierProgram ((E × E) × RoundState) := do
  let (ordinary,chiMessage) ← readPhase state chi
  VerifierProgram.grindProofOfWork (grindingBits 3)
  let challenge ← VerifierProgram.sampleChallenge
  return ((challenge,polyEval chiMessage challenge),update state ordinary challenge)

noncomputable def polynomial_reads (claim : E) : ReadsOnly (polynomial claim 3) :=
  (ReadsOnly.read _ (fun x => .ret x)).bind _ fun _ =>
    (reads_scalars 2).bind _ fun _ => .ret _

noncomputable def messages_reads (pairs : List (Bool × E)) : ReadsOnly (messages pairs) := by
  induction pairs with
  | nil => exact .ret []
  | cons pair rest ih =>
    rw [messages,List.mapM_cons]
    have head : ReadsOnly (if pair.1 then polynomial pair.2 3 else pure []) := by
      split
      · exact polynomial_reads _
      · exact .ret []
    exact head.bind _ fun _ => ih.bind _ fun _ => .ret _

noncomputable def chiRead_reads (chi : Option (E × Option E)) : ReadsOnly (chiRead chi) := by
  cases chi with
  | none => exact .ret []
  | some pair =>
    rcases pair with ⟨claim,mode⟩
    cases mode with
    | none => exact polynomial_reads _
    | some factor => exact (reads_scalars 2).bind _ fun _ => .ret _

noncomputable def readPhase_reads (state : RoundState) (chi : Option (E × Option E)) : ReadsOnly (readPhase state chi) :=
  (messages_reads _).bind _ fun _ => (chiRead_reads chi).bind _ fun _ => .ret _

private theorem lift_mapM {α β : Type} (list : List α) (f : α → VerifierProgram β) :
    list.mapM (fun a => (liftM (f a) : Checks β)) = liftM (list.mapM f) := by
  induction list with
  | nil =>
    change (pure [] : Checks (List β)) = liftM (pure [] : VerifierProgram (List β))
    rw [liftM_pure]
  | cons a rest ih => simp only [List.mapM_cons,liftM_bind,liftM_pure,ih]

private theorem messages_lift (pairs : List (Bool × E)) :
    (pairs.mapM fun (live,claim) => if live then liftM (polynomial claim 3) else (pure [] : Checks (List E))) =
      liftM (messages pairs) := by
  unfold messages
  rw [← lift_mapM]
  apply congrArg (List.mapM · pairs)
  funext pair
  rcases pair with ⟨live,claim⟩
  cases live with
  | false =>
    change (pure [] : Checks (List E)) = liftM (pure [] : VerifierProgram (List E))
    rw [liftM_pure]
  | true => rfl

private theorem chi_message (chi : Option (E × Option E)) :
    (match chi with
    | none => do
      VerifierProgram.grindProofOfWork (grindingBits 3)
      pure []
    | some (claim,factor) => sumcheckRoundPoly (if factor.isSome then 3 else 4) claim factor) =
      (do let message ← chiRead chi
          VerifierProgram.grindProofOfWork (grindingBits 3)
          return message) := by
  cases chi with
  | none => simp [chiRead]
  | some pair =>
    rcases pair with ⟨claim,mode⟩
    cases mode with
    | none => simp only [chiRead,polynomial,sumcheckRoundPoly,Option.isSome_none,Bool.false_eq_true,ite_false,bind_assoc,pure_bind]
    | some factor => simp only [chiRead,sumcheckRoundPoly,Option.isSome_some,ite_true,bind_assoc,pure_bind]

/-- All active messages precede a single common challenge. Freezing inactive
claims and updating their coordinate bookkeeping are deterministic steps. -/
theorem commonRound_eq (state : RoundState) (chi : Option (E × Option E)) :
    (commonRound chi).run state = program state chi := by
  unfold program readPhase
  simp only [bind_assoc,pure_bind]
  simp only [commonRound,StateT.run_bind,StateT.run_get,pure_bind]
  rw [messages_lift]
  simp only [StateT.run_liftM,bind_assoc,pure_bind]
  apply congrArg (fun continuation => messages ((liveFlags state).zip state.target) >>= continuation)
  funext ordinary
  cases chi
  all_goals try (rename_i pair; rcases pair with ⟨claim,mode⟩; cases mode)
  all_goals cases pending : state.pending.head?
  all_goals try (rename_i next; cases axis : next.axis)
  all_goals simp_all only [chiRead,polynomial,update,sumcheckRoundPoly,
    Option.isSome_none,Option.isSome_some,Bool.false_eq_true,
    ite_true,ite_false,StateT.run_bind,StateT.run_liftM,StateT.run_set,
    StateT.run_pure,bind_assoc,pure_bind]

end RCSModel.Soundness.SharedStep
end
