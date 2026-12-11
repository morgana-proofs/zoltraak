module

public import RCSModel.Recursive.FoldReplay

/-! Compose consecutive authenticated round receipts into a single sumcheck
run without restarting the duplex sponge between rounds. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile

def FoldRequestStep (fits : 52 ≤ bus) (m : Message bus) : Prop :=
  ∀ old : KeccakState, (∀ j : Fin 9, old[16+j.val] = m ⟨2+j.val,by omega⟩) →
    ∃ c q : E,
      let next := foldNextState old c q
      messageField m 13 (by omega) = challengeOf next ∧
      messageField m 24 (by omega) =
        (Accumulator.TensorSemantics.roundPolynomial (messageField m 11 (by omega)) c q).eval (challengeOf next) ∧
      ∀ j : Fin 9, next[16+j.val] = m ⟨15+j.val,by omega⟩

theorem messageField_eq_of_limbs {m n : Message bus} {a b : Nat} (ha : a+1 < bus) (hb : b+1 < bus)
    (words : ∀ j : Fin 2, m ⟨a+j.val,by omega⟩ = n ⟨b+j.val,by omega⟩) :
    messageField m a ha = messageField n b hb :=
  congrArg₂ (fun x y' ↦ word_to_F128 x + y * word_to_F128 y') (words 0) (words 1)

/-- Each emitted request fixes its prescribed coordinate. An arbitrary
initial state with the specified capacity works because duplex overwrites its rate. -/
theorem replay_round_requests (fits : 52 ≤ bus) (n : Nat) (m : Fin (n+1) → Message bus)
    (step : ∀ i, FoldRequestStep fits (m i))
    (link : ∀ (i : Fin n) (j : Fin 11),
      m i.succ ⟨2+j.val,by omega⟩ = m i.castSucc ⟨15+j.val,by omega⟩)
    (state : KeccakState) (cap : ∀ j : Fin 9, state[16+j.val] = m 0 ⟨2+j.val,by omega⟩) :
    ∃ coeffs : List (E × E), coeffs.length = n+1 ∧
      let run := replayFold state (messageField (m 0) 11 (by omega)) coeffs
      run.point = List.ofFn (fun i ↦ messageField (m i) 13 (by omega)) ∧
      run.claim = messageField (m (Fin.last n)) 24 (by omega) := by
  induction n generalizing state with
  | zero =>
    obtain ⟨c,q,fixed,computed,_⟩ := step 0 state cap
    refine ⟨[(c,q)],rfl,?_,computed.symm⟩
    simpa only [replayFold,List.ofFn_succ,List.ofFn_zero] using congrArg (fun x ↦ [x]) fixed.symm
  | succ n ih =>
    obtain ⟨c,q,fixed,computed,outCap⟩ := step 0 state cap
    let next := foldNextState state c q
    let tail := fun i : Fin (n+1) ↦ m i.succ
    have nextCap (j : Fin 9) : next[16+j.val] = tail 0 ⟨2+j.val,by omega⟩ := by
      exact (outCap j).trans (link 0 ⟨j.val,by omega⟩).symm
    have nextClaim : messageField (tail 0) 11 (by omega) = messageField (m 0) 24 (by omega) := by
      apply messageField_eq_of_limbs
      intro j
      have v := link 0 ⟨9+j.val,by omega⟩
      have zero : (0 : Fin (n+1)).castSucc = (0 : Fin (n+1+1)) := by ext; simp
      rw [zero] at v
      simpa only [tail,Fin.val_mk,← Nat.add_assoc] using v
    obtain ⟨cs,len,point,final⟩ := ih tail (fun i ↦ step i.succ) (fun i j ↦ link i.succ j) next nextCap
    rw [nextClaim,computed] at point final
    refine ⟨(c,q)::cs,by simp [len],?_,?_⟩
    · rw [List.ofFn_succ]
      exact congrArg₂ List.cons fixed.symm point
    · have last : (Fin.last n).succ = Fin.last (n+1) := Fin.ext rfl
      simpa only [replayFold,tail,last] using final

end RCSModel.Recursive.Components
