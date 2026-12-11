module

public import RCSModel.Soundness.KeccakReplayRounds
public import RCSModel.Accumulator.Correctness

/-! Byte-level advice-to-native replay of an entire exceptional component.
The prefix exports its wire width for the coupled base. The accumulated
matrix obligations are the only deferred hypothesis, also for short packs. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakReplay

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open RCSModel.Standalone KeccakOutput RCSModel.VerifierProgramLogic

private theorem first (s : Standalone.Layout) (id m : Nat) :
    Replays (liftM (firstProgram s id m)) (fun out ↦ out.2.output.length=11) := by
  apply Replays.lift
  intro out h
  simp only [firstProgram,Standalone.query,bind_assoc,possible_bind_iff,VerifierProgram.pure_eq,possible_ret_iff] at h
  obtain ⟨_,_,pt,sampled,v,_,rfl⟩ := h
  exact (makeFirst_shape s id m pt v (by
    have width := Accumulator.samples_possible_length _ _ sampled
    omega)).2.2

private theorem rewind (count start steps : Nat) (c : ChiClaim) (width : c.output.length=11) :
    Replays (KeccakRewind.rewind count start steps c) (fun out ↦ out.output.length=11) := by
  induction steps generalizing c with
  | zero => exact Replays.pure _ width
  | succ n ih => exact (chi count (start+n) false c width).bind fun next h ↦ ih next h

/-- Successful deferred and native prefixes return the same selected
component and claim after consuming exactly the same proof and sponge state. -/
theorem readPrefixReplays (s : Standalone.Layout) :
    Replays (readPrefix s) (fun out ↦ ∀ p, out=some p → p.claim.output.length=11) := by
  cases selected : (s.key.components.zip s.statement.counts).zipIdx.find?
      (fun ((c,n),_) ↦ c.keccak && n != 0) with
  | none =>
    simp only [readPrefix,selected]
    exact Replays.pure _ (by simp)
  | some item =>
    obtain ⟨⟨c,n⟩,id⟩ := item
    rw [selected_prefix s id c n selected]
    have loop (head : ChiClaim) :
        (List.range 11).reverse.foldlM (fun q d ↦ chiRound n.toNat (d+1) false q) head =
          KeccakRewind.rewind n.toNat 1 11 head := by
      rw [KeccakRewind.rewind_eq]; simp only [Nat.add_comm 1]
    simp only [loop]
    refine (first s id _).bind fun head width ↦ (rewind n.toNat 1 11 head.2 width).bind fun last lw ↦ ?_
    exact Replays.pure _ (by rintro p h; cases h; exact lw)

/-- The base replays both the shared round and the input sumcheck on the same
bytes. The final state differs solely by its erased advice cursor. -/
theorem base (s : Standalone.Layout) (p : Prefix) (width : p.claim.output.length=11) :
    Replays (Standalone.base s p) := by
  let m := min 4 (log2Ceil p.count)
  unfold Standalone.base
  refine (chi p.count 0 true p.claim width).bind fun c cw ↦ ?_
  have rounds : Replays (liftM (sumcheck c.value 3 (List.replicate (m+11) none)))
      (fun r ↦ r.1.length=m+11) := Replays.lift _ fun res hr ↦ by
    simpa using Accumulator.sumcheck_possible_length _ _ _ _ _ hr
  refine rounds.bind fun result size ↦ ?_
  obtain ⟨pt,v⟩ := result
  refine (liftAny VerifierProgram.readScalar).bind fun input _ ↦ ?_
  refine (project c cw (pt.drop m) (by simp [size])).bind fun factor _ ↦ ?_
  exact (liftAny _).bind fun _ _ ↦ Replays.pure _ trivial

end RCSModel.Soundness.KeccakReplay
end
