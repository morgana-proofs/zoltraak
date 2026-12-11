module

public import RCSModel.Soundness.ScheduleReplies

/-! Honest ordinary slots for the deployed common-round instruction. Native and
Boolean gates share a row width. The bus has its own width, and either side
may finish first. A finished slot keeps its value through later draws. -/
@[expose] public section
namespace RCSModel.Soundness.ScheduleHistory

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone RCSModel.Soundness.LowRounds RCSModel.VerifierProgramLogic
open SharedMessages SharedStep SharedChallenge KeccakCoupled

def number : Kind → Nat | .native => 0 | .boolean => 1 | .bus => 2

def kindAt : Nat → Kind | 0 => .native | 1 => .boolean | _ => .bus

theorem kind_number (k : Kind) : kindAt (number k)=k := by cases k <;> rfl

theorem number_kind (i : Nat) (small : i<3) : number (kindAt i)=i := by
  interval_cases i <;> rfl

def live (st : RoundState) (k : Kind) : Bool := st.pending.head?.elim false (enabled k)

def index {st : RoundState} (width : st.target.length=3) (k : Kind) : OIndex st :=
  ⟨number k, by rw [pairs_width width]; cases k <;> decide⟩

theorem pair_index {st : RoundState} (width : st.target.length=3) (k : Kind) :
    (pairs st)[(index width k).val] = (live st k,st.target.getD (number k) 0) := by
  have bound : number k < ((liveFlags st).zip st.target).length := by
    rw [List.length_zip,flags_width,width]; cases k <;> decide
  refine (List.getElem_zip (h := bound)).trans ?_
  have lt : number k < st.target.length := by rw [width]; cases k <;> decide
  have key : st.target.getD (number k) 0 = st.target[number k] := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
  rw [key]
  apply Prod.ext
  · cases k <;> cases head : st.pending.head? <;> simp [index,number,liveFlags,live,head,enabled]
  · rfl

noncomputable def history (plan : List Coordinate) (st : RoundState) : History := by
  classical
  exact if ok : Aligned plan st then ok.choose else []

theorem history_eq {plan st h} (r : Records plan st h) : history plan st=h := by
  classical
  have aligned : Aligned plan st := ⟨h,r⟩
  simpa [history,aligned] using aligned.choose_spec.unique r

def value (F : Family) (st : RoundState) (h : History) (k : Kind) : E :=
  F.sum (remaining k st.pending) (point k h) k

noncomputable def roundPoly (F : Family) (st : RoundState) (h : History) (k : Kind) : Polynomial E :=
  if live st k then F.honest (remaining k st.pending.tail) (point k h) k
  else Polynomial.C (value F st h k)

theorem round_degree (F : Family) (st : RoundState) (h : History) (k : Kind) :
    (roundPoly F st h k).natDegree ≤ 3 := by
  unfold roundPoly
  split
  · exact F.honest_degree _ _ _
  · simp

theorem round_split (F : Family) (st : RoundState) (h : History) (k : Kind) (v : E)
    (rel : Relation (ordinaryDescriptor (live st k,v)).1 v (roundPoly F st h k)) :
    v=value F st h k := by
  cases pending : st.pending with
  | nil => simpa [ordinaryDescriptor,Relation,roundPoly,live,pending] using rel
  | cons c tail =>
    cases flag : enabled k c with
    | false => simpa [ordinaryDescriptor,Relation,roundPoly,live,pending,flag] using rel
    | true =>
      have rest : remaining k (c::tail)=remaining k tail+1 := by simp [remaining,flag]
      apply Eq.symm
      simpa [ordinaryDescriptor,Relation,RoundSplit,roundPoly,value,live,pending,flag,rest,
        Family.boolean_sum] using rel

theorem updated_pending (st : RoundState) (ms : List (List E)) (x : E) :
    (update st ms x).pending = st.pending.tail := by
  cases hp : st.pending with
  | nil => simp [update,hp]
  | cons c tail => cases ax : c.axis <;> simp [update,hp,ax]

theorem folded_value (F : Family) {plan st h} (rec : Records plan st h) (ms : List (List E))
    (width : ms.length=3) (x : E) (k : Kind) :
    (roundPoly F st h k).eval x = value F (update st ms x) (history plan (update st ms x)) k := by
  cases pending : st.pending with
  | nil => simp [roundPoly,live,pending,update,history_eq rec]
  | cons c tail =>
    rw [history_eq (rec.step pending ms width x)]
    cases flag : enabled k c <;>
      simp [roundPoly,value,updated_pending,live,pending,flag,point_append,remaining,Family.bind_value]

/-- One candidate fixes three honest families over the real high-instance,
component and row schedule. Frozen slots consume no extra variable. -/
noncomputable def ordinarySlots {β : Type} (plan : List Coordinate) (families : β → Family) :
    OrdinarySlots β where
  reachable := Aligned plan
  preserves _ _ _ ok read r := preserved ok read r
  holds st q := ∀ k, st.target.getD (number k) 0 = value (families q) st (history plan st) k
  polynomial st q i := roundPoly (families q) st (history plan st) (kindAt i.val)
  degree _ _ _ _ := round_degree ..
  split st ok q checked := by
    intro k
    obtain ⟨h,rec⟩ := ok
    have correct := checked (index rec.targets k)
    rw [pair_index] at correct
    change Relation (ordinaryDescriptor (live st k,_)).1 _ (roundPoly _ _ _ (kindAt (number k))) at correct
    rw [kind_number] at correct
    exact round_split _ _ _ _ _ correct
  fold st chi data ok read r q next i := by
    obtain ⟨h,rec⟩ := ok
    have within : i.val < 3 := (pairs_width rec.targets) ▸ i.isLt
    let k := kindAt i.val
    have ord : number k=i.val := number_kind _ within
    have vals := congrArg (fun xs : List E ↦ xs.getD i.val 0) (next_targets rec.targets read r)
    have mapEval (ps : List (Polynomial E)) : (ps.map (Polynomial.eval r)).getD i.val 0 =
        (ps.getD i.val 0).eval r := by
      simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
      cases ps[i.val]? <;> simp
    rw [mapEval] at vals
    rw [← ord] at vals
    exact (by simpa only [ord] using vals.trans ((next k).trans
      (by rw [history_eq rec]; exact (folded_value _ rec _ (phase_count rec.targets read) r k).symm)))

end RCSModel.Soundness.ScheduleHistory
end
