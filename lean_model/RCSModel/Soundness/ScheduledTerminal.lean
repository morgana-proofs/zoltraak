module

public import RCSModel.Soundness.ScheduledResiduals
public import RCSModel.Soundness.ScheduleGeometry

/-! At schedule exhaustion each semantic family supplies the actual terminal
row claim. Gate and port row widths may differ, and the stored endpoint
list is independent of every ordinary matrix channel. -/
@[expose] public section
namespace RCSModel.Soundness.ScheduledChannels

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.Accumulator
open RCSModel.Soundness.MatrixAction GateTail BusSlot LowRounds ScheduleHistory

def rows (y z a slot gamma : List E) (ends : List (LocalPoint × E)) : GateResult :=
  ⟨0,y,z,⟨a,a,slot,gamma,[]⟩,ends⟩

theorem frame_join (s : Standalone.Layout) (lane y z a gamma : List E) (hy : y.length=highBits s)
    (hz : z.length=s.key.componentBits) :
    frame s (highBits s) lane [] gamma (y++z++a) = rows (lane++y) z a a gamma [] := by
  simp [frame,rows,← hy,← hz,List.append_assoc]

theorem rows_channel (s : Standalone.Layout) (w : Nat → UInt64) (ch : Fin 8) (y z a b t u gamma : List E)
    (left right : List (LocalPoint × E)) (gate : ch.val < 6 → a=b) (port : 6 ≤ ch.val → t=u) :
    channelValue s w (rows y z a t gamma left) ch = channelValue s w (rows y z b u gamma right) ch := by
  unfold channelValue
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  by_cases active : e.channel=ch
  · simp only [active,ite_true]
    apply congrArg (· * entryRead s w (rows y z a t gamma left) e)
    by_cases n : ch.val < 3
    · simp only [rowCoefficient,rows,active,n,ite_true,gate (by omega)]
    · by_cases bool : ch.val < 6
      · simp only [rowCoefficient,rows,active,n,bool,ite_false,ite_true,gate bool]
      · simp only [rowCoefficient,rows,active,n,bool,ite_false,port (by omega)]
  · simp [active]

theorem gate_rows (s : Standalone.Layout) (w : Nat → UInt64) (ch : Fin 8) (y z a t gamma : List E)
    (ends : List (LocalPoint × E)) (small : ch.val<6) :
    channelValue s w (rows y z a a gamma []) ch = channelValue s w (rows y z a t gamma ends) ch :=
  rows_channel _ _ _ _ _ _ _ _ _ _ _ _ (fun _ ↦ rfl) (by omega)

theorem native_rows (s : Standalone.Layout) (w : Nat → UInt64) (y z a t gamma : List E)
    (ends : List (LocalPoint × E)) (eq : E) :
    nativeValue s w (rows y z a a gamma []) eq = nativeValue s w (rows y z a t gamma ends) eq := by
  simp only [nativeValue,gate_rows _ _ 0 _ _ _ t _ ends (by decide),gate_rows _ _ 1 _ _ _ t _ ends (by decide),
    gate_rows _ _ 2 _ _ _ t _ ends (by decide)]

theorem operand_rows (s : Standalone.Layout) (w : Nat → UInt64) (ch : Fin 8) (y z a t gamma mu : List E)
    (ends : List (LocalPoint × E)) (small : ch.val<6) :
    operand s w (rows y z a a gamma []) mu ch = operand s w (rows y z a t gamma ends) mu ch := by
  unfold operand
  split
  · unfold bitTotal
    apply congrArg (Cube.sum 4)
    funext l
    exact congrArg (laneWeight mu l * ·) (gate_rows _ _ _ (l++y) _ _ _ _ ends small)
  · exact gate_rows _ _ _ _ _ _ _ _ ends small

theorem bus_rows (s : Standalone.Layout) (w : Nat → UInt64) (f : Frontier) (y z a t : List E)
    (ends : List (LocalPoint × E)) :
    busValue s w f (rows y z t t f.gamma []) = busValue s w f (rows y z a t f.gamma ends) := by
  have factor_eq (side : Bool) (v : E) :
      factor s w f.beta (rows y z t t f.gamma []) side v =
      factor s w f.beta (rows y z a t f.gamma ends) side v := by
    apply congrArg (· + slotCorrection s f.beta ((rows y z t t f.gamma []).withSlot (v::t)) side)
    exact rows_channel _ _ _ _ _ _ _ _ _ _ _ _ (by intro small; cases side <;> contradiction) (fun _ ↦ rfl)
  simp only [busValue,factor_eq]
  rfl

def terminalGate (st : RoundState) (s : Standalone.Layout) (f : Frontier) (ends : List (LocalPoint × E)) :=
  rows st.high st.components (st.rows.take s.key.outputBits) (st.rows.take (s.key.slotBits-1)) f.gamma ends

/-- Concrete terminal claims for either mode before the low-coordinate reduction. -/
def targets (s : Standalone.Layout) (w : Nat → UInt64) (tau q : LocalPoint) (f : Frontier)
    (mu : List E) (kappa : E) (g : GateResult) : Kind → E
  | .native => Cube.sum (lowBits s) (fun lane ↦ let g := {g with instances := lane++g.instances}
      nativeValue s w g (weight tau g))
  | .boolean => weight {q with y := q.y.drop (lowBits s)} g *
      (operand s w g mu 3 * operand s w g mu 4 + kappa * operand s w g mu 5)
  | .bus => Cube.sum (lowBits s) (fun lane ↦ busValue s w f {g with instances := lane++g.instances})

theorem terminal_value {s : Standalone.Layout} {st h} (record : Records (schedule s (lowBits s)) st h)
    (done_ : st.pending=[]) (w : Nat → UInt64) (tau q : LocalPoint) (f : Frontier)
    (mu : List E) (kappa : E) (ends : List (LocalPoint × E)) (k : Kind) :
    value (family s w tau q f mu kappa) st h k =
      targets s w tau q f mu kappa (terminalGate st s f ends) k := by
  let shape := terminal record done_
  let a := st.rows.take s.key.outputBits
  let t := st.rows.take (s.key.slotBits-1)
  have frame' (l row : List E) := frame_join s l st.high st.components row f.gamma shape.high shape.components
  simp only [value,remaining,done_,List.filter_nil,List.length_nil,Family.sum,Cube.sum,List.append_nil,
    shape.point_eq]
  cases k with
  | native =>
    change Cube.sum (lowBits s) _ = Cube.sum (lowBits s) _
    apply congrArg (Cube.sum (lowBits s))
    funext l
    simp only [rowLimit,frame' l (st.rows.take s.key.outputBits)]
    exact native_rows _ _ (l++st.high) _ _ t _ ends _
  | boolean =>
    change weight _ (frame _ _ [] [] _ _) * _ = weight _ _ * _
    simp only [rowLimit,frame' [] (st.rows.take s.key.outputBits)]
    simp only [List.nil_append,terminalGate,operand_rows _ _ 3 _ _ _ t _ _ ends (by decide),
      operand_rows _ _ 4 _ _ _ t _ _ ends (by decide),operand_rows _ _ 5 _ _ _ t _ _ ends (by decide)]
    rfl
  | bus =>
    change Cube.sum (lowBits s) _ = Cube.sum (lowBits s) _
    apply congrArg (Cube.sum (lowBits s))
    funext l
    simp only [rowLimit,frame' l (st.rows.take (s.key.slotBits-1))]
    exact bus_rows _ _ _ (l++st.high) _ a _ ends

end RCSModel.Soundness.ScheduledChannels
end
