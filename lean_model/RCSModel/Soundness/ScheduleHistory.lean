module

public import RCSModel.Soundness.LowFamilies
public import RCSModel.Soundness.SharedMessages

/-! Public state of the shared rounds. A prefix of the actual schedule fixes
which challenge went to which axis. In particular a frozen gate or bus slot
uses only the challenges for which its own family was active. -/
@[expose] public section
namespace RCSModel.Soundness.ScheduleHistory

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone
open RCSModel.VerifierProgramLogic RCSModel.Soundness.SharedStep RCSModel.Soundness.LowRounds

abbrev History := List (Coordinate × E)

def onAxis (a : Axis) (h : History) : List E :=
  h.filterMap fun (c,v) ↦ if c.axis=a then some v else none

def enabled (k : Kind) (c : Coordinate) : Bool := match k with
  | .bus => c.product
  | .native | .boolean => c.gate

def point (k : Kind) (h : History) : List E :=
  h.filterMap fun (c,v) ↦ if enabled k c then some v else none

def remaining (k : Kind) (cs : List Coordinate) := (cs.filter (enabled k)).length

structure Records (plan : List Coordinate) (st : RoundState) (h : History) : Prop where
  schedule : h.map Prod.fst ++ st.pending = plan
  high : onAxis .instance h = st.high
  components : onAxis .component h = st.components
  rows : onAxis .row h = st.rows
  targets : st.target.length=3

def Aligned (plan : List Coordinate) (st : RoundState) : Prop := ∃ h, Records plan st h

theorem initial (plan : List Coordinate) (vs : List E) (width : vs.length=3) (st : RoundState)
    (freshHigh : st.high=[]) (freshComp : st.components=[]) (freshRows : st.rows=[]) :
    Aligned plan {st with pending := plan,target := vs} :=
  ⟨[],rfl,freshHigh.symm,freshComp.symm,freshRows.symm,width⟩

theorem axis_cons (a : Axis) (c : Coordinate) (x : E) (rest : History) :
    onAxis a ((c,x)::rest) = if c.axis=a then x :: onAxis a rest else onAxis a rest := by
  by_cases h : c.axis=a <;> simp [onAxis,h]

theorem recover (h h' : History) (labels : h.map Prod.fst = h'.map Prod.fst)
    (same : ∀ a, onAxis a h = onAxis a h') : h=h' := by
  induction h generalizing h' with
  | nil =>
    cases h' with
    | nil => rfl
    | cons _ _ => simp at labels
  | cons cv rest ih =>
    rcases cv with ⟨c,x⟩
    cases h' with
    | nil => simp at labels
    | cons cv' rest' =>
      rcases cv' with ⟨c',x'⟩
      change c :: rest.map Prod.fst = c' :: rest'.map Prod.fst at labels
      have labelsTail := (List.cons.inj labels).2
      have sameCoordinate := (List.cons.inj labels).1
      subst c'
      have first : x :: onAxis c.axis rest = x' :: onAxis c.axis rest' := by
        simpa [axis_cons] using same c.axis
      obtain ⟨head,seen⟩ := List.cons.inj first
      subst x'
      have tail : ∀ a, onAxis a rest = onAxis a rest' := by
        intro a
        by_cases eq : c.axis=a
        · simpa only [← eq] using seen
        · simpa [axis_cons,eq] using same a
      rw [ih _ labelsTail tail]

theorem Records.unique {plan st h h'} (r : Records plan st h) (r' : Records plan st h') : h=h' := by
  apply recover _ _ (List.append_cancel_right (r.schedule.trans r'.schedule.symm))
  intro a
  cases a with
  | «instance» => exact r.high.trans r'.high.symm
  | component => exact r.components.trans r'.components.symm
  | row => exact r.rows.trans r'.rows.symm

theorem message_count {pairs : List (Bool × E)} {ms : List (List E)}
    (read : PossibleReturn (messages pairs) ms) : ms.length=pairs.length := by
  induction pairs generalizing ms with
  | nil => obtain rfl := (possible_ret_iff _ _).mp read; rfl
  | cons p ps ih =>
    rw [messages,List.mapM_cons] at read
    simp only [possible_bind_iff] at read
    obtain ⟨m,_,tail,ok,last⟩ := read
    obtain rfl := (possible_ret_iff _ _).mp last
    simp only [List.length_cons,ih ok]

theorem phase_count {st : RoundState} {chi data} (width : st.target.length=3)
    (actual : PossibleReturn (readPhase st chi) data) : data.1.length=3 := by
  unfold readPhase at actual
  simp only [possible_bind_iff] at actual
  obtain ⟨ordinary,read,chiMsg,_,last⟩ := actual
  obtain rfl := (possible_ret_iff _ _).mp last
  rw [message_count read,List.length_zip,width]
  cases hc : st.pending.head? <;> simp [liveFlags,hc]

theorem axis_append (a : Axis) (h : History) (c : Coordinate) (x : E) :
    onAxis a (h++[(c,x)]) = onAxis a h ++ (if c.axis=a then [x] else []) := by
  by_cases same : c.axis=a <;> simp [onAxis,same]

theorem point_append (k : Kind) (h : History) (c : Coordinate) (x : E) :
    point k (h++[(c,x)]) = point k h ++ (if enabled k c then [x] else []) := by
  cases flag : enabled k c <;> simp [point,flag]

theorem Records.step {plan st h} (record : Records plan st h) {c rest}
    (pending : st.pending=c::rest) (ms : List (List E)) (width : ms.length=3) (x : E) :
    Records plan (update st ms x) (h++[(c,x)]) := by
  have plan' : h.map Prod.fst ++ c::rest = plan := by simpa only [pending] using record.schedule
  cases c with | mk axis gate product =>
    cases axis <;> constructor <;>
      simp [update,pending,axis_append,plan',record.high,record.components,record.rows,width,record.targets]

theorem preserved {plan st} (aligned : Aligned plan st) {chi data}
    (actual : PossibleReturn (readPhase st chi) data) (r : E) : Aligned plan (update st data.1 r) := by
  obtain ⟨h,rec⟩ := aligned
  cases pending : st.pending with
  | nil => exact ⟨h,by simpa [update,pending] using rec⟩
  | cons c rest => exact ⟨_,rec.step pending _ (phase_count rec.targets actual) r⟩

end RCSModel.Soundness.ScheduleHistory
end
