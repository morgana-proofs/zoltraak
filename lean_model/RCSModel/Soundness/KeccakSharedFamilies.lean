module

public import RCSModel.Soundness.SharedCertificate
public import RCSModel.Soundness.KeccakRewind

/-! Concrete honest χ polynomials for the coupled base round. These are
derived from real Keccak states; their degrees and native message relations
are theorems, not caller-supplied certificates. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakSharedFamilies

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Complete Polynomial
open RCSModel.Standalone RCSModel.Soundness.SharedChallenge

noncomputable def packPolynomial (states : States) (packBits : Nat) (xi : E)
    (weights point bound : List E) (short : bound.length < point.length) : Polynomial E :=
  Classical.choose ((KeccakPacking.eqFamily (fun _ : Unit => states) packBits xi weights point) () bound short).1

theorem pack_degree (states : States) (packBits : Nat) (xi : E)
    (weights point bound : List E) (short : bound.length < point.length) :
    (packPolynomial states packBits xi weights point bound short).natDegree ≤ 2 :=
  (Classical.choose_spec ((KeccakPacking.eqFamily (fun _ : Unit => states) packBits xi weights point) () bound short).1).1

theorem pack_eval (states : States) (packBits : Nat) (xi : E)
    (weights point bound : List E) (short : bound.length < point.length) (r : E) :
    (packPolynomial states packBits xi weights point bound short).eval r =
      KeccakPacking.family states packBits xi weights point (bound++[r]) :=
  ((Classical.choose_spec ((KeccakPacking.eqFamily (fun _ : Unit => states) packBits xi weights point) () bound short).1).2 r).symm

theorem pack_relation (states : States) (packBits : Nat) (xi : E)
    (weights point bound : List E) (short : bound.length < point.length) (claim : E) :
    Relation (.equality point[bound.length]) claim
      (packPolynomial states packBits xi weights point bound short) ↔
      claim = KeccakPacking.family states packBits xi weights point bound := by
  rw [Relation,RoundSplit,pack_eval,pack_eval,
    ← ((KeccakPacking.eqFamily (fun _ : Unit => states) packBits xi weights point) () bound short).2]
  exact eq_comm

noncomputable def wirePolynomial (states : States) (packBits : Nat) (xi : E)
    (weights pack bound : List E) (short : bound.length < 11) : Polynomial E :=
  Classical.choose ((FX_plainFamily packBits xi weights (fun _ : Unit => states) (KeccakPacking.rotate pack)) () bound short).1

theorem wire_degree (states : States) (packBits : Nat) (xi : E)
    (weights pack bound : List E) (short : bound.length < 11) :
    (wirePolynomial states packBits xi weights pack bound short).natDegree ≤ 3 :=
  (Classical.choose_spec ((FX_plainFamily packBits xi weights (fun _ : Unit => states) (KeccakPacking.rotate pack)) () bound short).1).1

theorem wire_eval (states : States) (packBits : Nat) (xi : E)
    (weights pack bound : List E) (short : bound.length < 11) (r : E) :
    (wirePolynomial states packBits xi weights pack bound short).eval r =
      FX states packBits xi weights (KeccakPacking.rotate pack) (bound++[r]) :=
  ((Classical.choose_spec ((FX_plainFamily packBits xi weights (fun _ : Unit => states) (KeccakPacking.rotate pack)) () bound short).1).2 r).symm

theorem wire_relation (states : States) (packBits : Nat) (xi : E)
    (weights pack bound : List E) (short : bound.length < 11) (claim : E) :
    Relation .plain claim (wirePolynomial states packBits xi weights pack bound short) ↔
      claim = FX states packBits xi weights (KeccakPacking.rotate pack) bound := by
  rw [Relation,RoundSplit,wire_eval,wire_eval,
    ← ((FX_plainFamily packBits xi weights (fun _ : Unit => states) (KeccakPacking.rotate pack)) () bound short).2]
  exact eq_comm

end RCSModel.Soundness.KeccakSharedFamilies
end
