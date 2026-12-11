module

public import RCSModel.Soundness.ChildGateReplay

/-! The recursive child exports exactly the obligations needed to accept
the same byte string with the standalone native verifier. This implication
holds for each permutation, so it also applies to a sampled ROM permutation. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakReplay

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Semantics (KeccakState)
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Accumulator.TensorSemantics

def ValidRounds (o : Obligations) : Prop :=
  ∀ q ∈ o.keccak, q.value = contraction KeccakMatrix.entries matrixBits q.weight

/-- Proof, transcript, roots, read log, tensor and Keccak obligations all
agree across the two modes when the emitted Keccak matrix claims are true. -/
theorem reduceNative (π : KeccakState → KeccakState) (s : Standalone.Layout) (lanes : Nat)
    (advice : Option (List E)) (t t' : VerifierProgramState) (o : Obligations)
    (accepted : Executes π (reduce s lanes advice) t o t') (valid : ValidRounds o) :
    Executes π (reduce s lanes none) t o t' := by
  unfold reduce at accepted ⊢
  obtain ⟨u,t₁,header,rest⟩ := executes_seq.mp accepted
  obtain ⟨u₂,t₂,stack,rest⟩ := executes_seq.mp rest
  obtain ⟨ood,t₃,sampled,rest⟩ := executes_seq.mp rest
  obtain ⟨⟨pre,st₄⟩,t₄,pfx,rest⟩ := executes_seq.mp rest
  obtain ⟨⟨g,st₅⟩,t₅,gate,rest⟩ := executes_seq.mp rest
  obtain ⟨tensor,t₆,opened,rest⟩ := executes_seq.mp rest
  obtain ⟨_,t₇,exhaust,ret⟩ := executes_seq.mp rest
  obtain ⟨rfl,rfl⟩ := executes_pure.mp ret
  obtain ⟨_,shape,first⟩ := readPrefixReplays s π {advice} t₃ pre st₄ t₄ pfx
  obtain ⟨sub,_,second⟩ := gates s pre shape π st₄ t₄ g st₅ t₅ gate
  have correct : Correct st₅ := valid
  have init := first (fun q h ↦ correct q (sub h))
  refine executes_seq.mpr ⟨u,t₁,header,executes_seq.mpr ⟨u₂,t₂,stack,executes_seq.mpr
    ⟨ood,t₃,sampled,executes_seq.mpr ⟨(pre,native st₄),t₄,init,executes_seq.mpr
    ⟨(g,native st₅),t₅,second correct,executes_seq.mpr ⟨tensor,t₆,opened,?_⟩⟩⟩⟩⟩⟩
  change Executes π (pure ({tensor,keccak := st₅.obligations} : Obligations)) t₆ _ _
  have cursor : t₆=t₇ := by
    cases cond : st₅.advice.elim true List.isEmpty with
    | false => simp [Executes,VerifierProgram.require,cond,LeanVM.Protocol.Compile.run] at exhaust
    | true =>
      simp only [cond,Bool.true_eq,VerifierProgram.require,ite_true] at exhaust
      exact (executes_pure.mp exhaust).2
  exact executes_pure.mpr ⟨rfl,cursor⟩

/-- A successful exported child, a true fresh tensor claim, and true fixed
Keccak matrix obligations imply acceptance of that exact child proof. -/
theorem defer_implies_verify (π : KeccakState → KeccakState) (s : Standalone.Layout)
    (proof : Proof) (advice : List E) (o : Obligations)
    (deferred : deferWith (m := Id) π s proof advice = some o) (rounds : ValidRounds o)
    (tensor : s.key.freshValue o.tensor = o.tensor.value) : verifyWith (m := Id) π s proof = true := by
  cases lane : proof.getLast? with
  | none => simp [deferWith,lane] at deferred
  | some lanes =>
    let digest := KeccakHash.keccak256With (m := Id) π s.bytes
    let seed := π (seedInput s.key.programId digest)
    let initial : VerifierProgramState := ⟨⟨seed,[],none⟩,proof.dropLast,[],{}⟩
    simp only [deferWith,lane,Bind.bind] at deferred
    cases result : run (m := Id) π (reduce s lanes.toNat (some advice)) initial with
    | none => rw [result] at deferred; contradiction
    | some pair =>
      obtain ⟨out,last⟩ := pair
      rw [result] at deferred
      change (if last.proof.isEmpty then some out else none) = some o at deferred
      cases empty : last.proof.isEmpty with
      | false => simp [empty] at deferred
      | true =>
          simp [empty] at deferred
          subst out
          have ok := reduceNative π s lanes.toNat (some advice) initial last o result rounds
          have full : Executes π (verifyProgram s lanes.toNat) initial () last :=
            executes_seq.mpr ⟨o,last,ok,by simp [Executes,VerifierProgram.require,tensor,LeanVM.Protocol.Compile.run]; rfl⟩
          simp only [Standalone.verifyWith,lane,runProof,Bind.bind]
          rw [show run (m := Id) π (verifyProgram s lanes.toNat) initial = some ((),last) from full]
          exact empty
end RCSModel.Soundness.KeccakReplay
end
