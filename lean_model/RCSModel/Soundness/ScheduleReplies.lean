module

public import RCSModel.Soundness.ScheduleHistory
public import RCSModel.Soundness.KeccakCoupledSlots

/-! The three ordinary replies evaluated at the shared challenge are exactly
the target vector carried by the executable verifier into the next round. -/
@[expose] public section
namespace RCSModel.Soundness.ScheduleHistory

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open RCSModel.Standalone RCSModel.VerifierProgramLogic
open RCSModel.Soundness.SharedMessages RCSModel.Soundness.SharedStep RCSModel.Soundness.KeccakCoupled

def nextValue (x : E) (mv : List E × E) : E :=
  if mv.1.isEmpty then mv.2 else polyEval mv.1 x

theorem evaluated_messages (ps : List (Bool × E)) (ms : List (List E))
    (read : PossibleReturn (messages ps) ms) (x : E) :
    (ordinaryReplies ps ms).map (Polynomial.eval x) =
      (ms.zip (ps.map Prod.snd)).map (nextValue x) := by
  induction ps generalizing ms with
  | nil => obtain rfl := (possible_ret_iff _ _).mp read; rfl
  | cons p ps ih =>
    rw [messages,List.mapM_cons] at read
    simp only [possible_bind_iff] at read
    obtain ⟨m,head,tail,rest,last⟩ := read
    obtain rfl := (possible_ret_iff _ _).mp last
    rcases p with ⟨live,v⟩
    change ((if live then listPoly m else Polynomial.C v).eval x ::
      (ordinaryReplies ps tail).map (Polynomial.eval x)) =
      nextValue x (m,v) :: (tail.zip (ps.map Prod.snd)).map (nextValue x)
    rw [ih _ rest]
    cases live with
    | false =>
      obtain rfl := (possible_ret_iff _ _).mp head
      simp [nextValue]
    | true =>
      change PossibleReturn (Standalone.polynomial v 3) m at head
      unfold Standalone.polynomial at head
      simp only [possible_bind_iff] at head
      obtain ⟨c,_,cs,_,last⟩ := head
      obtain rfl := (possible_ret_iff _ _).mp last
      simp [nextValue,eval_listPoly]

theorem evaluated_inactive (ps : List (Bool × E)) (ms : List (List E))
    (width : ms.length=ps.length) (frozen : ∀ p ∈ ps, p.1=false) (x : E) :
    (ordinaryReplies ps ms).map (Polynomial.eval x) = ps.map Prod.snd := by
  induction ps generalizing ms with
  | nil => cases ms <;> rfl
  | cons p ps ih =>
    cases ms with
    | nil => simp at width
    | cons m tail =>
      have cold := frozen p List.mem_cons_self
      have len := Nat.succ.inj width
      change (if p.1 then listPoly m else Polynomial.C p.2).eval x ::
        (ordinaryReplies ps tail).map (Polynomial.eval x) = p.2 :: ps.map Prod.snd
      simp [cold,ih tail len (fun a ha ↦ frozen a (List.mem_cons_of_mem _ ha))]

theorem flags_width (st : RoundState) : (liveFlags st).length=3 := by
  cases h : st.pending.head? <;> simp [liveFlags,h]

theorem pairs_width {st : RoundState} (width : st.target.length=3) : (pairs st).length=3 := by
  simp [pairs,flags_width,width]

theorem next_targets {st : RoundState} (width : st.target.length=3) {χ data}
    (read : PossibleReturn (readPhase st χ) data) (x : E) :
    (ordinaryReplies (pairs st) data.1).map (Polynomial.eval x) = (update st data.1 x).target := by
  unfold readPhase at read
  simp only [possible_bind_iff] at read
  obtain ⟨ms,ro,chi,_,last⟩ := read
  obtain rfl := (possible_ret_iff _ _).mp last
  change PossibleReturn (messages (pairs st)) ms at ro
  have values : (pairs st).map Prod.snd = st.target :=
    List.map_snd_zip (by simp [width,flags_width])
  change (ordinaryReplies (pairs st) ms).map (Polynomial.eval x) = (update st ms x).target
  cases pending : st.pending.head? with
  | none =>
    rw [evaluated_inactive _ _ (message_count ro) _ x,values]
    · simp [update,pending]
    · intro p hp
      have first := List.of_mem_zip hp
      simpa [liveFlags,pending] using first.1
  | some c =>
    rw [evaluated_messages _ _ ro,values]
    cases axis : c.axis <;> simp [update,pending,axis,nextValue]

end RCSModel.Soundness.ScheduleHistory
end
