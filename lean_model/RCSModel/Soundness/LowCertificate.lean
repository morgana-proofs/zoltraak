module

public import RCSModel.Soundness.LowFamilies

/-! Interactive soundness of the actual three-message loop on the low instance
coordinates. Each round has a fresh prover read before the next common draw. -/
@[expose] public section
namespace RCSModel.Soundness.LowRounds

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open RCSModel.Standalone RCSModel.Accumulator.PublicPrefix RCSModel.VerifierProgramLogic SharedChallenge
open scoped ENNReal

def degree : Kind → Nat | .native => 3 | .boolean => 2 | .bus => 3

theorem received {v : LowClaims E} {m : LowClaims (List E)}
    (actual : PossibleReturn (lowMessages v) m) (k : Kind) :
    PossibleReturn (polynomial (entry v k) (degree k)) (entry m k) := by
  unfold lowMessages at actual
  simp only [possible_bind_iff] at actual
  obtain ⟨n,hn,b,hb,p,hp,rest⟩ := actual
  obtain rfl := (possible_ret_iff _ _).mp rest
  cases k
  · exact hn
  · exact hb
  · exact hp

noncomputable def readsPolynomial (claim : E) (d : Nat) : ReadsOnly (polynomial claim d) :=
  (ReadsOnly.read _ (fun x ↦ .ret x)).bind _ fun _ ↦ (reads_scalars _).bind _ fun _ ↦ .ret _

noncomputable def readsMessages (v : LowClaims E) : ReadsOnly (lowMessages v) :=
  (readsPolynomial _ _).bind _ fun _ ↦ (readsPolynomial _ _).bind _ fun _ ↦
    (readsPolynomial _ _).bind _ fun _ ↦ .ret _

def Alive (F : β → Family) (carry : β → Prop) (n : Nat) (pre : List E) (v : LowClaims E) (q : β) : Prop :=
  (∀ k, entry v k = (F q).sum n pre k) ∧ carry q

theorem unfold_round (n : Nat) (pre : List E) (v : LowClaims E) :
    lowRounds (n+1) pre v = (do
      let m ← lowMessages v
      let r ← VerifierProgram.sampleChallenge
      lowRounds n (pre++[r]) (m.evaluate r)) := rfl

theorem three_fits : errE 3 ≤ εmsg := by
  simpa only [pow_zero,one_mul,errE,div_eq_mul_inv] using discount_le 0 3 (by decide)

noncomputable def sampleSpec {β : Type} [Finite β] {C : List Ev → Set β}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ 1) (F : β → Family) (carry : β → Prop)
    (n : Nat) (pre : List E) (v : LowClaims E) (m : LowClaims (List E))
    (actual : PossibleReturn (lowMessages v) m) :
    Spec VerifierProgram.sampleChallenge (Doomed C (Alive F carry (n+1) pre v))
      (fun r ↦ Doomed C (Alive F carry n (pre++[r]) (m.evaluate r))) εmsg (errE 3) 0 := by
  let msg := fun k ↦ listPoly (entry m k)
  have parsed (k : Kind) := SharedRound.decoded (degree k) (by cases k <;> decide) _ _ (received actual k)
  have decode (k : Kind) : Relation .plain (entry v k) (msg k) := (parsed k).2
  have bound (k : Kind) : (msg k).natDegree ≤ 3 :=
    (parsed k).1.trans (by cases k <;> decide)
  have S := SharedChallenge.specification (ε := εmsg) (T := 0) stable size carry (fun _ ↦ .plain)
    (entry v) msg (fun q ↦ (F q).honest n pre) decode bound (fun q ↦ (F q).honest_degree n pre)
  simp only [Nat.cast_one,one_mul,add_zero] at S
  refine S.mono ?_ ?_ le_rfl le_rfl le_rfl
  · intro h wrong
    apply wrong.mono
    rintro q ⟨checks,kept⟩
    refine ⟨fun k ↦ ?_,kept⟩
    exact (checks k : ((F q).honest n pre k).eval 0 + ((F q).honest n pre k).eval 1 = _).symm.trans
      ((F q).boolean_sum n pre k)
  · intro r h wrong
    apply wrong.mono
    rintro q ⟨checks,kept⟩
    refine ⟨fun k ↦ ?_,kept⟩
    simpa only [msg,eval_listPoly,Family.bind_value,evaluate_entry] using checks k

/-- The same candidate must satisfy all three cube sums after each common draw,
as well as every deferred condition carried unchanged through the loop. -/
noncomputable def roundsSpec {β : Type} [Finite β] {C : List Ev → Set β}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ 1) (F : β → Family) (carry : β → Prop)
    (n : Nat) (pre : List E) (v : LowClaims E) :
    Spec (lowRounds n pre v) (Doomed C (Alive F carry n pre v))
      (fun out h ↦ out.1.length = pre.length+n ∧ Doomed C (Alive F carry 0 out.1 out.2) h)
      εmsg 0 0 := by
  induction n generalizing pre v with
  | zero =>
    exact (Spec.ret (pre,v)).mono (fun _ h ↦ ⟨rfl,h⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | succ n ih =>
    rw [unfold_round]
    let A := Alive F carry (n+1) pre v
    refine (initialRead stable A three_fits (readsMessages v)).bind' fun m ↦ ?_
    by_cases read : PossibleReturn (lowMessages v) m
    · refine ((sampleSpec stable size F carry n pre v m read).mono (fun _ h ↦ h.2)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun r ↦ ?_
      refine (ih (pre++[r]) (m.evaluate r)).mono (fun _ h ↦ h) ?_ le_rfl le_rfl le_rfl
      rintro out h ⟨len,bad⟩
      exact ⟨by simpa [Nat.add_assoc,Nat.add_comm 1 n] using len,bad⟩
    · exact Compile.Spec.dead.mono (fun _ h ↦ read h.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end RCSModel.Soundness.LowRounds
end
