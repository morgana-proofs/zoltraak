module

public import RCSModel.Soundness.KeccakBase
public import RCSModel.Soundness.LowOpening

/-! Commitment-root preservation in both modes. The Keccak proof only
reads scalars and samples challenges. The same bounds cover a child using
external matrix advice, including an exhausted advice list. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakMoves

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open RCSModel.Standalone KeccakCoupled

def Allowed {α : Type} (program : VerifierProgram α) := Moves G64 False (fun _ ↦ True) (fun _ ↦ False) program

private theorem chain {α β : Type} {p : VerifierProgram α} {k : α → VerifierProgram β}
    (hp : Allowed p) (hk : ∀ a, Allowed (k a)) : Allowed (p >>= k) := Moves.seq' hp fun a _ ↦ hk a

private theorem product (count depth : Nat) (c : ChiClaim) : Allowed (KeccakProduct.program count depth c) := by
  unfold KeccakProduct.program
  unfold Allowed
  with_reducible refine Moves.seq' (Moves.readN productBits) fun coeff _ ↦ ?_
  exact Moves.seq' (Moves.require _) fun _ _ ↦
    Moves.seq (Moves.grindP fun _ ↦ by decide) (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦ Moves.pure trivial)
      fun _ _ _ ↦ Moves.startsSample_sampleChallenge _

private theorem project (c : ChiClaim) (weights wire : List E) (st : RoundState) :
    Allowed ((c.project weights wire).run st) := by
  cases b : c.beta with
  | none => simp only [ChiClaim.project,b,StateT.run_pure]; trivial
  | some beta =>
    cases a : st.advice with
    | none => rw [KeccakProjection.project_computed _ _ _ _ a]; trivial
    | some xs =>
      cases xs <;>
        simp [ChiClaim.project,b,a,StateT.run_bind,StateT.run_get,StateT.run_set,
          StateT.run_map,VerifierProgram.bind,VerifierProgram.pure_eq,Allowed,Moves] <;> trivial

private theorem terminal (c : ChiClaim) (xi : E) (pack wire : List E) (v : E) (st : RoundState) :
    Allowed ((KeccakTerminal.nativeTerminal c xi pack wire v).run st) := by
  simp only [KeccakTerminal.nativeTerminal,StateT.run_bind,StateT.run_liftM,StateT.run_pure,bind_assoc,pure_bind]
  exact Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
    Moves.seq' (project ..) fun _ _ ↦ Moves.seq' (Moves.require _) fun _ _ ↦
    Moves.seq (Moves.grindP fun _ ↦ by decide) (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦ Moves.pure trivial)
      fun _ _ _ ↦ Moves.startsSample_sampleChallenge _

private theorem common (χ : Option (E × Option E)) (st : RoundState) : Allowed ((commonRound χ).run st) := by
  rw [SharedStep.commonRound_eq]
  unfold SharedStep.program
  exact Moves.seq' (LowRounds.readsMoves (SharedStep.readPhase_reads ..)) fun _ _ _ ↦ trivial

theorem flushMoves (xs : List Coordinate) (st : RoundState) : Allowed ((flush xs).run st) := by
  induction xs generalizing st with
  | nil => trivial
  | cons x xs ih =>
    simp only [flush,List.forIn_cons,bind_assoc,pure_bind,StateT.run_bind]
    exact Moves.seq' (common ..) fun next _ ↦ ih next.2

private theorem draw (coupled first wire : Bool) (v : E) (factor : Option E) (st : RoundState) :
    Allowed ((drawChi coupled first wire v factor).run st) := by
  unfold drawChi
  split
  · simp only [StateT.run_bind,StateT.run_liftM,StateT.run_pure,bind_assoc,pure_bind]
    have size : (if factor.isSome then 3 else 4) ≤ 2^67 := by split <;> decide
    exact Moves.seq (moves_sumcheckRoundPoly_le (B := 64) size _ _)
      (fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦ Moves.pure trivial) fun _ _ _ ↦ Moves.startsSample_sampleChallenge _
  · cases wire with
    | false => simp only [Bool.false_eq_true,ite_false]; exact common ..
    | true =>
      simp only [Bool.true_eq,ite_true,StateT.run_bind,StateT.run_get,pure_bind]
      exact Moves.seq' (flushMoves _ _) fun next _ ↦ common _ next.2

private theorem loop {α : Type} (f : α → E → Checks (E × E)) (ok : ∀ a v st, Allowed ((f a v).run st))
    (xs : List α) (v : E) (pre : List E) (st : RoundState) : Allowed ((iterate f xs v pre).run st) := by
  induction xs generalizing v pre st with
  | nil => trivial
  | cons a xs ih =>
    simp only [iterate,List.forIn_cons,bind_assoc,pure_bind,StateT.run_bind]
    exact Moves.seq' (ok ..) fun next _ ↦ ih _ _ next.2

theorem chi (count depth : Nat) (coupled : Bool) (c : ChiClaim) (st : RoundState) :
    Allowed ((chiRound count depth coupled c).run st) := by
  rw [KeccakProduct.chiRound_eq]
  simp only [StateT.run_bind,StateT.run_liftM,bind_assoc,pure_bind]
  with_reducible refine chain (product count depth c) fun res ↦ ?_
  let A := fun (e : E × Nat) v ↦ drawChi coupled (e.2 == 0) false v (some e.1)
  let B := fun (_ : Nat) v ↦ drawChi coupled false true v none
  change Allowed (do
    let x ← (iterate A c.pack.zipIdx res.2 []).run st
    let y ← (iterate B (List.range 11) x.1.1 []).run x.2
    (KeccakTerminal.nativeTerminal c res.1 x.1.2 y.1.2 y.1.1).run y.2)
  exact chain (loop A (fun x v t ↦ draw coupled (x.2 == 0) false v (some x.1) t)
      c.pack.zipIdx res.2 [] st) fun x ↦
    chain (loop B (fun _ v t ↦ draw coupled false true v none t) (List.range 11) x.1.1 [] x.2)
      fun y ↦ terminal c res.1 x.1.2 y.1.2 y.1.1 y.2

private theorem rewind (count start steps : Nat) (c : ChiClaim) (st : RoundState) :
    Allowed ((KeccakRewind.rewind count start steps c).run st) := by
  induction steps generalizing c st with
  | zero => trivial
  | succ n ih =>
    rw [KeccakRewind.rewind,StateT.run_bind]
    with_reducible exact chain (chi count (start+n) false c st) fun res ↦ ih res.1 res.2

private theorem first (s : Standalone.Layout) (id : Nat) (n : UInt32) :
    Allowed (KeccakOutput.firstProgram s id (log2Ceil n.toNat)) := by
  unfold KeccakOutput.firstProgram Standalone.query
  simp only [bind_assoc]
  have size : log2Ceil n.toNat+1+11 ≤ 2^67 := by
    have := n.toNat_lt
    have := Nat.log2_le_self (n.toNat-1)
    unfold log2Ceil bitLength
    split <;> omega
  exact Moves.seq (Moves.grindP fun _ ↦ grindingBits_le_of size)
    (fun _ _ ↦ Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦ Moves.pure trivial)
    fun _ _ _ ↦ Moves.startsSample_sampleChallenges (by omega) _

theorem readPrefixMoves (s : Standalone.Layout) (st : RoundState) : Allowed ((readPrefix s).run st) := by
  cases selected : (s.key.components.zip s.statement.counts).zipIdx.find?
      (fun ((c,n),_) ↦ c.keccak && n != 0) with
  | none => simp only [readPrefix,selected,StateT.run_pure]; trivial
  | some item =>
    obtain ⟨⟨c,n⟩,id⟩ := item
    rw [KeccakOutput.prefix_run selected st]
    with_reducible refine chain (first s id n) fun head ↦ chain (rewind n.toNat 1 11 head.2 st) fun _ ↦ ?_
    trivial

theorem base (s : Standalone.Layout) (p : Prefix) (st : RoundState) : Allowed ((Standalone.base s p).run st) := by
  rw [KeccakInput.base_run]
  with_reducible refine chain (chi p.count 0 true p.claim st) fun out ↦ ?_
  unfold KeccakInput.closing
  let m := min 4 (log2Ceil p.count)
  have check : Allowed (sumcheck out.1.value 3 (List.replicate (m+11) none)) :=
    moves_sumcheck (by decide) _ _
  with_reducible refine chain check fun res ↦ ?_
  obtain ⟨pt,v⟩ := res
  have scalar : Allowed VerifierProgram.readScalar := Moves.readE
  with_reducible refine chain scalar fun _ ↦ chain (project out.1 out.1.weights (pt.drop m) out.2) fun _ ↦ ?_
  exact Moves.seq' (Moves.require _) fun _ _ ↦ Moves.pure trivial

end RCSModel.Soundness.KeccakMoves
end
