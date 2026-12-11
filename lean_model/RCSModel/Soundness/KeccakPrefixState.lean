module

public import RCSModel.Soundness.KeccakPrefix

/-! The private prefix samples eleven sets of coordinates before the global
round schedule is initialized. Its only mutable field in native mode is the
list of recorded matrix projections. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakOutput

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open RCSModel.Standalone RCSModel.VerifierProgramLogic

def ordinaryPart (st : RoundState) := (st.pending,st.target,st.high,st.components,st.rows)

theorem record_ordinary (c : ChiClaim) (pt : List E) (v : E) (st : RoundState) :
    ordinaryPart (KeccakProjection.record c pt v st) = ordinaryPart st := by
  cases beta : c.beta <;> simp [ordinaryPart,KeccakProjection.record,beta]

private theorem round_state (count d : Nat) (c : ChiClaim) (st : RoundState) (native : st.advice = none)
    (out : ChiClaim × RoundState) (run : PossibleReturn ((chiRound count d false c).run st) out) :
    out.2.advice = none ∧ ordinaryPart out.2 = ordinaryPart st := by
  rw [KeccakRound.native_run _ _ _ _ native] at run
  simp only [possible_bind_iff,VerifierProgram.pure_eq,possible_ret_iff] at run
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := run
  exact ⟨KeccakProjection.record_advice_none _ _ _ _ native,record_ordinary ..⟩

private theorem rewind_state (count start steps : Nat) (c : ChiClaim) (st : RoundState)
    (native : st.advice = none) (out : ChiClaim × RoundState)
    (run : PossibleReturn ((KeccakRewind.rewind count start steps c).run st) out) :
    out.2.advice = none ∧ ordinaryPart out.2 = ordinaryPart st := by
  induction steps generalizing c st with
  | zero =>
    change PossibleReturn (.ret (c,st)) out at run
    obtain rfl := (possible_ret_iff _ _).mp run
    exact ⟨native,rfl⟩
  | succ n ih =>
    simp only [KeccakRewind.rewind,StateT.run_bind,possible_bind_iff] at run
    obtain ⟨mid,first,rest⟩ := run
    have step := round_state _ _ _ _ native _ first
    have next := ih _ _ step.1 rest
    exact ⟨next.1,next.2.trans step.2⟩

/-- Every actual native prefix return preserves the ordinary coordinates
and targets, including when the component list contains no live Keccak call. -/
theorem prefix_state (s : Standalone.Layout) (st : RoundState) (native : st.advice = none)
    (out : Option Prefix × RoundState) (run : PossibleReturn ((readPrefix s).run st) out) :
    out.2.advice = none ∧ ordinaryPart out.2 = ordinaryPart st := by
  cases selected : (s.key.components.zip s.statement.counts).zipIdx.find?
      (fun ((c,n),_) ↦ c.keccak && n != 0) with
  | none =>
    simp only [readPrefix,selected,StateT.run_pure,VerifierProgram.pure_eq,possible_ret_iff] at run
    obtain rfl := run
    exact ⟨native,rfl⟩
  | some item =>
    rcases item with ⟨⟨c,n⟩,id⟩
    rw [prefix_run selected st] at run
    simp only [possible_bind_iff,VerifierProgram.pure_eq,possible_ret_iff] at run
    obtain ⟨_,_,last,h,rfl⟩ := run
    exact rewind_state _ _ _ _ _ native last h

end RCSModel.Soundness.KeccakOutput
end
