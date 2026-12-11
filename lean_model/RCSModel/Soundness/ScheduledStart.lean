module

public import RCSModel.Soundness.ScheduledTerminal
public import RCSModel.Soundness.PackedInitial
import Mathlib.Data.List.Intervals

/-! Shape and Boolean-cube value of the shared gate claims at the start of
the actual schedule. The RMFE product and the high-coordinate sumcheck sum
the same groups under two enumeration orders. -/
@[expose] public section
namespace RCSModel.Soundness.ScheduledChannels

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.Accumulator
open RCSModel.Accumulator.TensorSemantics RCSModel.Soundness.MatrixAction
open GateTail LowRounds ScheduleHistory Finset

theorem remaining_schedule (s : Standalone.Layout) (low : Nat) (k : Kind) :
    remaining k (schedule s low) = (s.header.instanceBits.toNat-low)+s.key.componentBits+
      rowLimit s.key.outputBits (s.key.slotBits-1) k := by
  have filt (n w : Nat) (le : w≤n) : ((List.range n).filter (fun i ↦ decide (i<w))).length=w := by
    rw [← List.Ico.zero_bot,List.Ico.filter_lt,List.Ico.length,Nat.sub_zero,Nat.min_eq_right le]
  cases k <;> simp [schedule,remaining,enabled,rowLimit,List.filter_replicate,List.filter_map,
    Function.comp_def,filt,Nat.le_max_left,Nat.le_max_right,Nat.add_assoc]

theorem initial_holds {β : Type} (s : Standalone.Layout) (F : β → Family) (st : RoundState)
    (freshY : st.high=[]) (freshZ : st.components=[]) (freshR : st.rows=[])
    (n b p : E) (q : β) :
    (ordinarySlots (schedule s (lowBits s)) F).holds
       {st with pending := schedule s (lowBits s),target := [n,b,p]} q ↔
    ∀ k, entry ⟨n,b,p⟩ k = (F q).sum
      (highBits s+s.key.componentBits+rowLimit s.key.outputBits (s.key.slotBits-1) k) [] k := by
  let plan := schedule s (lowBits s)
  have record : Records plan {st with pending := plan,target := [n,b,p]} [] :=
    ⟨rfl,freshY.symm,freshZ.symm,freshR.symm,rfl⟩
  change (∀ k, [n,b,p].getD (number k) 0 = _ ) ↔ _
  dsimp only [plan] at record
  simp only [history_eq record,value,remaining_schedule,point,List.filterMap_nil,highBits]
  have idx (k : Kind) : [n,b,p].getD (number k) 0 = entry ⟨n,b,p⟩ k := by cases k <;> rfl
  simp only [idx]

theorem cube_fin (n : Nat) (f : List E → E) :
    Cube.sum n f = ∑ i : Fin (2^n), f (booleanPoint n i.val) :=
  (Cube.sum_indices n f).trans (Fin.sum_univ_eq_sum_range _ _).symm

theorem grid (a b c : Nat) (f : List E → E) :
    Cube.sum (a+b+c) f = ∑ r : Fin (2^c), ∑ y : Fin (2^a), ∑ z : Fin (2^b),
      f (booleanPoint a y ++ booleanPoint b z ++ booleanPoint c r) := by
  rw [Nat.add_assoc,cube_sum_append]
  simp_rw [cube_sum_append b c,cube_fin]
  simp only [List.append_assoc]
  let term := fun (y : Fin (2^a)) (z : Fin (2^b)) (r : Fin (2^c)) ↦
    f (booleanPoint a y ++ (booleanPoint b z ++ booleanPoint c r))
  change (∑ y, ∑ z, ∑ r, term y z r) = ∑ r, ∑ y, ∑ z, term y z r
  calc
    _ = ∑ y, ∑ r, ∑ z, term y z r := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem gamma_free (s : Standalone.Layout) (w : Nat → UInt64) (ch : Fin 8) (y z a gamma : List E)
    (gate : ch.val<6) :
    channelValue s w (rows y z a a gamma []) ch = channelValue s w (rows y z a [] [] []) ch := by
  unfold channelValue
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  by_cases live : e.channel=ch
  · simp only [live,ite_true,rowCoefficient,rows,gate,entryRead]
  · simp [live]

theorem packed_operand_grid (s : Standalone.Layout) (w : Nat → UInt64) (mu gamma : List E)
    (i : PackedRows.Groups s) (ch : Fin 8) (gate : ch.val<6) (mode : s.key.rmfe=true) :
    let y := booleanPoint (s.header.instanceBits.toNat-4) i.2.1
    let z := booleanPoint s.key.componentBits i.2.2
    let a := booleanPoint s.key.outputBits i.1
    operand s w (rows y z a a gamma []) mu ch = bitTotal s w (PackedRows.groupGate s i) mu ch := by
  intro y z a
  simp only [operand,mode,ite_true,bitTotal]
  apply congrArg (Cube.sum 4)
  funext l
  exact congrArg (laneWeight mu l * ·) (gamma_free s w ch (l++y) z a gamma gate)

theorem packed_start_value (s : Standalone.Layout) (w : Nat → UInt64) (tau q : LocalPoint) (f : Frontier)
    (mu : List E) (kappa : E) (mode : s.key.rmfe=true) (ha : q.a.length=s.key.outputBits)
    (hy : q.y.length=s.header.instanceBits.toNat) (hz : q.z.length=s.key.componentBits) :
    (family s w tau q f mu kappa).sum (highBits s+s.key.componentBits+s.key.outputBits) [] .boolean =
       PackedRows.initialValue s w q mu kappa := by
  have szEq : highBits s=s.header.instanceBits.toNat-4 := by simp [highBits,lowBits,mode]
  rw [Family.sum,grid,szEq,PackedRows.initialValue,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  have hh : (q.y.drop 4).length=s.header.instanceBits.toNat-4 := by simp [hy]
  let i : PackedRows.Groups s := ⟨r,y,z⟩
  have operand' (ch : Fin 8) (small : ch.val < 6) := packed_operand_grid s w mu f.gamma i ch small mode
  change weight _ (frame _ _ [] [] _ _) * _ = PackedRows.groupWeight s q i * _
  simp only [List.nil_append]
  rw [frame_join s [] _ _ _ f.gamma ((booleanPoint_length _ _).trans szEq.symm) (booleanPoint_length _ _)]
  simp only [List.nil_append]
  dsimp only at operand'
  have ea := eqEval_booleanPoint q.a r.val
  have ey := eqEval_booleanPoint (q.y.drop 4) y.val
  have ez := eqEval_booleanPoint q.z z.val
  rw [ha] at ea
  rw [hh] at ey
  rw [hz] at ez
  apply congrArg₂ (·*·)
  · change eqEval q.a _ * eqEval (q.y.drop (lowBits s)) _ * eqEval q.z _ = _
    dsimp only [rows]
    rw [show lowBits s=4 by simp [lowBits,mode],ea,ey,ez]
    rfl
  · exact congrArg₂ (·+·) (congrArg₂ (·*·) (operand' 3 (by decide)) (operand' 4 (by decide)))
      (congrArg (kappa * ·) (operand' 5 (by decide)))

end RCSModel.Soundness.ScheduledChannels
end
