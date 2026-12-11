module

public import RCSModel.Soundness.ScheduledFamilies
public import RCSModel.Soundness.KeccakDraw

/-! Shape of the deployed schedule. Its final ordinary points contain every
instance and component challenge and exactly the row prefix of that slot. -/
@[expose] public section
namespace RCSModel.Soundness.ScheduleHistory

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone
open LowRounds KeccakCoupled

def rowCoord (g p i : Nat) : Coordinate := ⟨.row,i<g,i<p⟩

def rowLimit (g p : Nat) : Kind → Nat | .native | .boolean => g | .bus => p

def selected (f : Coordinate → Bool) (h : History) : List E :=
  h.filterMap fun cv ↦ if f cv.1 then some cv.2 else none

theorem selected_cons (f : Coordinate → Bool) (c : Coordinate) (x : E) (t : History) :
    selected f ((c,x)::t) = if f c then x :: selected f t else selected f t := by
  cases flag : f c <;> simp [selected,flag]

theorem uniform (f : Coordinate → Bool) (h : History) (b : Bool)
    (all : ∀ c ∈ h.map Prod.fst, f c=b) :
    selected f h = if b then h.map Prod.snd else [] := by
  induction h with
  | nil => cases b <;> rfl
  | cons cv tail ih =>
    obtain ⟨c,x⟩ := cv
    have head := all c (by simp)
    have rest := ih (fun c hc ↦ all c (List.mem_cons_of_mem _ hc))
    rw [selected_cons,head,rest]; cases b <;> rfl

theorem point_eq (k : Kind) (h : History) : point k h = selected (enabled k) h := by
  rfl

theorem onAxis_eq (a : Axis) (h : History) : onAxis a h = selected (fun c ↦ decide (c.axis=a)) h := by
  simp [onAxis,selected]

theorem rows_point (g p : Nat) (k : Kind) (h : History) (start : Nat)
    (labels : h.map Prod.fst = (List.range' start h.length).map (rowCoord g p)) :
    point k h = (h.map Prod.snd).take (rowLimit g p k-start) := by
  induction h generalizing start with
  | nil => simp [point]
  | cons cv tail ih =>
    obtain ⟨c,x⟩ := cv
    simp only [List.length_cons,List.range'_succ,List.map_cons] at labels
    have same : c = rowCoord g p start := (List.cons.inj labels).1
    have tailLabels := (List.cons.inj labels).2
    subst c
    have eval : enabled k (rowCoord g p start) = decide (start < rowLimit g p k) := by cases k <;> rfl
    have rest := ih (start+1) tailLabels
    rw [point_eq,selected_cons,← point_eq]
    by_cases lt : start < rowLimit g p k
    · have cut : rowLimit g p k-start = (rowLimit g p k-(start+1))+1 := by omega
      simp [eval,lt,cut,rest]
    · have zero : rowLimit g p k-start=0 := by omega
      have zero' : rowLimit g p k-(start+1)=0 := by omega
      simp [eval,lt,zero,zero',rest]

structure EndShape (s : Standalone.Layout) (low : Nat) (st : RoundState) (h : History) : Prop where
  high : st.high.length=s.header.instanceBits.toNat-low
  components : st.components.length=s.key.componentBits
  rows : st.rows.length=max (s.key.slotBits-1) s.key.outputBits
  point_eq : ∀ k, point k h = st.high ++ st.components ++ st.rows.take (rowLimit s.key.outputBits (s.key.slotBits-1) k)

theorem terminal {s : Standalone.Layout} {low st h} (rec : Records (schedule s low) st h)
    (done_ : st.pending=[]) : EndShape s low st h := by
  let g := s.key.outputBits
  let p := s.key.slotBits-1
  have labs : h.map Prod.fst = (List.replicate (s.header.instanceBits.toNat-low) ⟨.instance,true,true⟩ ++
      List.replicate s.key.componentBits ⟨.component,true,true⟩) ++
      (List.range (max p g)).map (rowCoord g p) := by
    have labs := rec.schedule
    rw [done_,List.append_nil] at labs
    refine labs.trans ?_
    dsimp [schedule,g,p,rowCoord]
    simp only [List.append_assoc]
    rfl
  obtain ⟨ij,rs,split,ijLabs,rowLabs⟩ := List.map_eq_append_iff.mp labs
  obtain ⟨ys,zs,ijSplit,yLabs,zLabs⟩ := List.map_eq_append_iff.mp ijLabs
  subst ij h
  have lengths := fun {α : Type} {l r : List α} (eq : l=r) ↦ congrArg List.length eq
  have ly := lengths yLabs
  have lz := lengths zLabs
  have lr := lengths rowLabs
  simp only [List.length_map,List.length_replicate,List.length_range] at ly lz lr
  have yUni (f : Coordinate → Bool) := uniform f ys (f ⟨.instance,true,true⟩) (by
    intro c hc; rw [yLabs] at hc; rw [(List.mem_replicate.mp hc).2])
  have zUni (f : Coordinate → Bool) := uniform f zs (f ⟨.component,true,true⟩) (by
    intro c hc; rw [zLabs] at hc; rw [(List.mem_replicate.mp hc).2])
  have rUni (a : Axis) := uniform (fun c ↦ decide (c.axis=a)) rs (decide (Axis.row=a)) (by
    intro c hc; rw [rowLabs] at hc; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc; rfl)
  have splitSel (f : Coordinate → Bool) :
      selected f (ys++zs++rs) = selected f ys ++ selected f zs ++ selected f rs := by simp [selected]
  have axes (a : Axis) := onAxis_eq a (ys++zs++rs) |>.trans (splitSel _)
  have axY : st.high=ys.map Prod.snd := by
    rw [← rec.high,axes,yUni,zUni,rUni]; simp
  have axZ : st.components=zs.map Prod.snd := by
    rw [← rec.components,axes,yUni,zUni,rUni]; simp
  have axR : st.rows=rs.map Prod.snd := by
    rw [← rec.rows,axes,yUni,zUni,rUni]; simp
  refine ⟨by simpa [axY] using ly,by simpa [axZ] using lz,by simpa [axR,g,p] using lr,?_⟩
  intro k
  have rowPoint := rows_point g p k rs 0 (by simpa [lr,List.range_eq_range'] using rowLabs)
  simp only [Nat.sub_zero] at rowPoint
  have eY : enabled k ⟨.instance,true,true⟩ = true := by cases k <;> rfl
  have eZ : enabled k ⟨.component,true,true⟩ = true := by cases k <;> rfl
  rw [point_eq,splitSel,yUni,zUni,eY,eZ,← point_eq,rowPoint,axY,axZ,axR]
  rfl

theorem live_head {s : Standalone.Layout} {low st c tail} (aligned : Aligned (schedule s low) st)
    (pending : st.pending=c::tail) : (pairs st).any Prod.fst=true := by
  obtain ⟨h,record⟩ := aligned
  have mem : c ∈ schedule s low := by rw [← record.schedule,pending]; simp
  have active : c.gate=true ∨ c.product=true := by
    simp only [schedule,List.mem_append,List.mem_map] at mem
    rcases mem with (hi | hz) | ⟨i,lt,rfl⟩
    · rw [(List.mem_replicate.mp hi).2]; exact Or.inl rfl
    · rw [(List.mem_replicate.mp hz).2]; exact Or.inl rfl
    · have bound := List.mem_range.mp lt
      simp only [decide_eq_true_eq]
      omega
  have atSlot (k : Kind) (flag : enabled k c=true) : (pairs st).any Prod.fst=true := by
    apply List.any_eq_true.mpr
    refine ⟨_,List.getElem_mem (index record.targets k).isLt,?_⟩
    rw [pair_index]
    simp [live,pending,flag]
  rcases active with gate | port
  · exact atSlot .native gate
  · exact atSlot .bus port

theorem flushActive {β : Type} (s : Standalone.Layout) (low : Nat) (F : β → Family) :
    FlushActive (ordinarySlots (schedule s low) F) :=
  fun _ aligned _ _ pending _ ↦ live_head aligned pending

end RCSModel.Soundness.ScheduleHistory
end
