module

public import RCSModel.Standalone.Execution
public import RCSModel.Accumulator.ProgramLogic

/-! A successful concrete transcript discharges the closing PCS computation and the directly
evaluated tensor obligation. This is a structural lemma for the probabilistic soundness proof. -/

@[expose] public section

namespace RCSModel.Soundness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (StackClaim commitStack readOod)
open RCSModel.VerifierProgramLogic
open RCSModel.Standalone

structure ExecutionTrace (s : Layout) (lanes : Nat) (advice : Option (List E)) (o : Obligations) where
  admitted : s.valid ∧ 1 ≤ lanes ∧ lanes ≤ 64
  commitment : PossibleReturn (commitStack s.stack s.statement.logInvRate.toNat lanes) ()
  ood : StackClaim
  ood_read : PossibleReturn (readOod s.stack) ood
  initial : Option Prefix
  before : RoundState
  after : RoundState
  initial_read : PossibleReturn (readPrefix s {advice}) (initial,before)
  gate : GateResult
  gates_read : PossibleReturn (gates s initial before) (gate,after)
  point : LocalPoint
  witness : E
  contraction : PossibleReturn (contract s gate) (o.tensor,point,witness)
  opening : PossibleReturn (openTiled s point witness gate.endpoints ood) ()
  advice_used : after.advice.elim true List.isEmpty = true
  claims : o.keccak = after.obligations

theorem reduction_trace (s : Layout) (lanes : Nat) (advice : Option (List E)) (o : Obligations)
    (h : PossibleReturn (reduce s lanes advice) o) : Nonempty (ExecutionTrace s lanes advice o) := by
  unfold reduce at h
  simp only [openGateWitness,possible_bind_iff] at h
  obtain ⟨⟨⟩,had,⟨⟩,hc,ood,ho,⟨p,before⟩,hp,⟨g,after⟩,hg,_,⟨⟨q,r,v⟩,hq,⟨⟩,hw,ret⟩,⟨⟩,hu,heq⟩ := h
  cases (possible_ret_iff _ _).mp ret
  have eq := (possible_ret_iff _ _).mp heq
  subst o
  exact ⟨⟨(possible_require_iff _).mp had,hc,ood,ho,p,before,after,hp,g,hg,r,v,hq,hw,(possible_require_iff _).mp hu,rfl⟩⟩

theorem verifier_trace (s : Layout) (lanes : Nat)
    (h : PossibleReturn (verifyProgram s lanes) ()) :
    ∃ o, Nonempty (ExecutionTrace s lanes none o) ∧ s.key.freshValue o.tensor = o.tensor.value := by
  obtain ⟨o,ho,ht⟩ := (possible_bind_iff ..).mp h
  exact ⟨o,reduction_trace _ _ _ _ ho,(possible_require_iff _).mp ht⟩

theorem verifyWith_trace (π : KeccakState → KeccakState) (s : Layout) (proof : Proof)
    (h : verifyWith (m := Id) π s proof = true) :
    ∃ lanes o, proof.getLast? = some lanes ∧ Nonempty (ExecutionTrace s lanes.toNat none o) ∧
      s.key.freshValue o.tensor = o.tensor.value := by
  cases matched : proof.getLast? with
  | none => simp [verifyWith, matched] at h
  | some lanes =>
    let digest := KeccakHash.keccak256With (m := Id) π s.bytes
    let initial : VerifierProgramState :=
      ⟨⟨π (seedInput s.key.programId digest),[],none⟩,proof.dropLast,[],{}⟩
    let prog := verifyProgram s lanes.toNat
    change verifyWith (m := Id) π s proof = true at h
    cases run_ok : run (m := Id) π prog initial with
    | none =>
      simp only [verifyWith, matched, runProof, Bind.bind, pure] at h
      change (match run (m := Id) π prog initial with
        | some (_, s) => s.proof.isEmpty | none => false) = true at h
      rw [run_ok] at h
      contradiction
    | some answer =>
      obtain ⟨⟨⟩,last⟩ := answer
      obtain ⟨o,trace,value⟩ := verifier_trace s lanes.toNat (run_success_possible π _ _ _ _ run_ok)
      exact ⟨lanes,o,rfl,trace,value⟩

end RCSModel.Soundness
