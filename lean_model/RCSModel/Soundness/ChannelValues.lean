module

public import RCSModel.Soundness.BusChildren

/-! The residual vector expressed in terms of the prover's actual channel reads. This
form can be used before drawing the slot bit: all non-port values are already fixed. -/
@[expose] public section
namespace RCSModel.Soundness.ChannelBatch

open LeanVM.Parameters LeanVM.Protocol.Verifier
open RCSModel.Standalone RCSModel.Soundness.MatrixAction RCSModel.Soundness.BusSlot

def BooleanFits (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (bits : List E)
    (merged : Option (List E × E)) : Prop :=
  let h := channelValue s w g
  match merged with
  | none => bits.getD 0 0 = h 3 ∧ bits.getD 1 0 = h 4 ∧ bits.getD 2 0 = h 5
  | some (weights,v) => v = dot weights [h 3,h 4,h 5]

def GatesFit (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (r : ChannelReads) : Prop :=
  let h := channelValue s w g
  r.native.getD 0 0 = h 0 ∧ r.native.getD 1 0 = h 1 ∧ r.native.getD 2 0 = h 2 ∧
    BooleanFits s w g r.boolean r.merged

def PortsFit (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (r : ChannelReads) : Prop :=
  r.ports.getD 0 0 = channelValue s w g 6 ∧ r.ports.getD 1 0 = channelValue s w g 7

private theorem allEight (p : Fin 8 → Prop) : (∀ i, p i) ↔
    p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 ∧ p 6 ∧ p 7 := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  rfl

private theorem allSix (p : Fin 6 → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 ∧ p 5 := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  rfl

theorem errors_zero (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (r : ChannelReads) :
    (∀ i, errors s w g r i = 0) ↔ GatesFit s w g r ∧ PortsFit s w g r := by
  rcases r with ⟨n,b,l,merged⟩
  cases merged with
  | none =>
    change (∀ i : Fin 8, errors s w g ⟨n,b,l,none⟩ i = 0) ↔ _
    rw [allEight (fun i ↦ errors s w g ⟨n,b,l,none⟩ i = 0)]
    unfold errors GatesFit BooleanFits PortsFit
    simp [and_assoc,sub_eq_zero]
    intros; rfl
  | some pair =>
    rcases pair with ⟨previous,v⟩
    change (∀ i : Fin 6, errors s w g ⟨n,b,l,some (previous,v)⟩ i = 0) ↔ _
    rw [allSix (fun i ↦ errors s w g ⟨n,b,l,some (previous,v)⟩ i = 0)]
    unfold errors GatesFit BooleanFits PortsFit
    simp [and_assoc,sub_eq_zero]
    intros; rfl

theorem badReads_iff (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (r : ChannelReads) :
    badReads s w g r ↔ ¬(GatesFit s w g r ∧ PortsFit s w g r) ∨
      ∃ i, Opening.endpointError s w g.endpoints i ≠ 0 := by
  rw [← errors_zero]
  classical
  simp only [badReads,not_forall]

theorem gatesFit_child (s : Standalone.Layout) (w : Nat → UInt64) (beta : E) (g : GateResult)
    (r : ChannelReads) (l t : List E) (x : E) :
    let out := busChild s beta g r l t x
    GatesFit s w out.1 out.2 ↔ GatesFit s w g r := by
  have keep (i : Fin 8) (hi : i.val < 6) :=
    nonport_slot (s := s) w g (x::g.operands.slot) i hi
  dsimp only [GatesFit,BooleanFits,busChild]
  simp only [keep 0 (by decide),keep 1 (by decide),keep 2 (by decide),keep 3 (by decide),
    keep 4 (by decide),keep 5 (by decide)]

theorem portsFit_child (s : Standalone.Layout) (w : Nat → UInt64) (beta : E) (g : GateResult)
    (r : ChannelReads) (l t : List E) (x : E) :
    let out := busChild s beta g r l t x
    PortsFit s w out.1 out.2 ↔ multilinearEval l [x] = factor s w beta g false x ∧
      multilinearEval t [x] = factor s w beta g true x :=
  and_congr (decoded_port w g r beta x l t false) (decoded_port w g r beta x l t true)

end RCSModel.Soundness.ChannelBatch
end
