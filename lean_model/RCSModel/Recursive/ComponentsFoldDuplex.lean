module

public import RCSModel.Recursive.ComponentsFoldPort

/-! The two coefficients of each ordinary recursive fold round are absorbed
in exactly the order and field encoding of the standalone duplex transcript. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile

private theorem field_limbs (m : Message bus) (i : Nat) (h : i+1 < bus) :
    messageField m i h = E.ofLimbs (K.ofLane (m ⟨i,by omega⟩)) (K.ofLane (m ⟨i+1,h⟩)) := by
  rw [ofLimbs_eq]
  exact congrArg (_ + ·) (mul_comm _ _)

private theorem lane_at (s : KeccakState) (i : Fin 25) : Keccak.lane s i.val = s[i.val] := by
  simp only [Keccak.lane,Array.getD,show i.val < s.toArray.size by simp,dite_true]
  rfl

private def rateWord (m : Message bus) (fits : 52 ≤ bus) (i : Fin 16) : UInt64 :=
  ([m ⟨2,by omega⟩,m ⟨3,by omega⟩,0,1,m ⟨6,by omega⟩,m ⟨7,by omega⟩,0,1] : List UInt64).getD i.val 0

private theorem rate_matches (fits : 52 ≤ bus) (p : AbstractPermCS.Ports (Message bus) 1 1)
    (valid : (foldRoundComponent.toConcrete bus).toAbstract.relation p) (i : Fin 16) :
    p.send 0 ⟨2+i.val,by omega⟩ = rateWord (p.send 0) fits i := by
  fin_cases i <;> first | rfl | exact sent_constant foldRoundComponent p valid (0 : Fin 1) _ 0 rfl
                         | exact sent_constant foldRoundComponent p valid (0 : Fin 1) _ 1 rfl

private theorem pending_rate (fits : 52 ≤ bus) (m : Message bus) :
    pendingLanes [(messageField m 2 (by omega),dsObserve),(messageField m 6 (by omega),dsObserve)] =
      [m ⟨2,by omega⟩,m ⟨3,by omega⟩,0,1,m ⟨6,by omega⟩,m ⟨7,by omega⟩,0,1] := by
  simp [pendingLanes,field_limbs,K.lane,K.ofLane,dsObserve]

private theorem capacity_ports (fits : 52 ≤ bus) (p : AbstractPermCS.Ports (Message bus) 1 1)
    (valid : (foldRoundComponent.toConcrete bus).toAbstract.relation p) (i : Fin 9) :
    p.send 0 ⟨18+i.val,by omega⟩ = p.receive 0 ⟨2+i.val,by omega⟩ ∧
    p.send 0 ⟨43+i.val,by omega⟩ = p.receive 0 ⟨15+i.val,by omega⟩ := by
  have shape : ∀ j : Fin 9,
      foldRoundComponent.sends[0].getD (18+j.val) (.constant 0) = foldRoundComponent.receives[0].getD (2+j.val) (.constant 0) ∧
      foldRoundComponent.sends[0].getD (43+j.val) (.constant 0) = foldRoundComponent.receives[0].getD (15+j.val) (.constant 0) := by decide
  exact ⟨sent_received_same foldRoundComponent p valid (0 : Fin 1) (0 : Fin 1) _ _ (shape i).1,
    sent_received_same foldRoundComponent p valid (0 : Fin 1) (0 : Fin 1) _ _ (shape i).2⟩

/-- The authenticated component call executes a standalone duplex permutation.
Only its nine capacity lanes are needed from the preceding transcript state.
Both the challenge fed to the polynomial and all nine returned capacity lanes
agree with this permutation. -/
theorem fold_round_duplex (fits : 52 ≤ bus) (p : AbstractPermCS.Ports (Message bus) 1 1)
    (valid : (foldRoundComponent.toConcrete bus).toAbstract.relation p)
    (call : KeccakCall fits (p.send 0)) (old : KeccakState)
    (prior : ∀ i : Fin 9, old[16+i.val] = p.receive 0 ⟨2+i.val,by omega⟩) :
    let c := messageField (p.send 0) 2 (by omega)
    let q := messageField (p.send 0) 6 (by omega)
    let next := keccakF1600 (duplexInput ⟨old,[(c,dsObserve),(q,dsObserve)],none⟩)
    messageField (p.receive 0) 13 (by omega) = challengeOf next ∧
    messageField (p.receive 0) 24 (by omega) =
      (Accumulator.TensorSemantics.roundPolynomial (messageField (p.receive 0) 11 (by omega)) c q).eval
        (challengeOf next) ∧
      ∀ i : Fin 9, next[16+i.val] = p.receive 0 ⟨15+i.val,by omega⟩ := by
  dsimp only
  obtain ⟨s,input,output⟩ := call.lanes fits _
  let pending := [(messageField (p.send 0) 2 (by omega),dsObserve),(messageField (p.send 0) 6 (by omega),dsObserve)]
  have state : s = duplexInput ⟨old,pending,none⟩ := by
    ext k hk
    have read := (input ⟨k,hk⟩).symm
    simp only [duplexInput,Vector.getElem_ofFn]
    split
    next h =>
      exact read.trans (by rw [show pendingLanes pending = _ from pending_rate fits (p.send 0)]
                           exact rate_matches fits p valid ⟨k,h⟩)
    next h =>
      let i : Fin 9 := ⟨k-16,by omega⟩
      have off : 16+i.val = k := by dsimp [i]; omega
      have msg : 18+i.val = 2+k := by omega
      rw [lane_at old ⟨k,hk⟩]
      have cap := (capacity_ports fits p valid i).1.trans (prior i).symm
      simpa only [msg,off] using read.trans (by simpa only [msg,off] using cap)
  obtain ⟨fixed,computed⟩ := fold_round_ports fits p valid
  have challenge : messageField (p.receive 0) 13 (by omega) = challengeOf (keccakF1600 s) := by
    rw [fixed,field_limbs,challengeOf]
    exact congrArg₂ (fun a b ↦ E.ofLimbs (K.ofLane a) (K.ofLane b))
      ((output 0).trans (lane_at (keccakF1600 s) 0).symm) ((output 1).trans (lane_at (keccakF1600 s) 1).symm)
  rw [← state,← challenge]
  refine ⟨rfl,computed,?_⟩
  intro i
  have w := output (⟨16+i.val,by omega⟩ : Fin 25)
  simp only [Fin.val_mk,← Nat.add_assoc] at w
  exact w.symm.trans (capacity_ports fits p valid i).2

end RCSModel.Recursive.Components
