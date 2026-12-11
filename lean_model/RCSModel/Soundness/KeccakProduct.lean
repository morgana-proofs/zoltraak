module

public import RCSModel.Soundness.KeccakPadding
public import RCSModel.Soundness.ProductProjection

/-! The actual Keccak product/projection message and its adaptive challenge.
This uses the native partial-pack suppression. The honest polynomial is the
pinned RMFE χ polynomial on the actual states and native half-first point. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakProduct

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front
open RCSModel.Standalone RCSModel.Soundness.KeccakPadding
open scoped ENNReal

/-- Native ordering is half first, followed by the remaining instance bits;
the donor polynomial indexes the instance pack before the half. -/
def donorPoint (claim : ChiClaim) : List E := claim.pack.drop 1 ++ [claim.pack.headD 0]

noncomputable def honestPolynomial (states : States) (packBits : Nat) (claim : ChiClaim) : Polynomial E :=
  Gpoly states packBits (donorPoint claim) claim.weights

noncomputable def target (states : States) (packBits count depth : Nat) (claim : ChiClaim) : E :=
  (∑ i ∈ Finset.range 16, claim.mu.getD i 0 *
    projE (rmfeProject.getD i 0) (honestPolynomial states packBits claim)) +
    ChiClaim.iota claim.weights depth (claim.pack.headD 0) * activeWeight claim.mu (claim.pack.drop 1) count

/-- Exactly the scalar prefix of `Standalone.chiRound`. -/
def program (count depth : Nat) (claim : ChiClaim) : VerifierProgram (E × E) := do
  let coeff ← VerifierProgram.readScalars productBits
  VerifierProgram.require (projection claim.mu coeff +
    ChiClaim.iota claim.weights depth (claim.pack.headD 0) *
      activeWeight claim.mu (claim.pack.drop 1) count = claim.value)
  VerifierProgram.grindProofOfWork (grindingBits (productBits-1))
  let xi ← VerifierProgram.sampleChallenge
  return (xi,polyEval coeff xi)

theorem honest_degree (states : States) (packBits : Nat) (claim : ChiClaim) :
    (honestPolynomial states packBits claim).natDegree ≤ 46 := natDegree_Gpoly ..

theorem projection_check (states : States) (packBits count depth : Nat) (claim : ChiClaim)
    (width : claim.mu.length = 16) (coeff : List E)
    (correct : ∀ i < 47, coeff.getD i 0 = (honestPolynomial states packBits claim).coeff i)
    (checked : projection claim.mu coeff + ChiClaim.iota claim.weights depth (claim.pack.headD 0) *
      activeWeight claim.mu (claim.pack.drop 1) count = claim.value) :
    claim.value = target states packBits count depth claim := by
  rw [← checked,target,projection,projected_eq _ _ width _ correct]

/-- The unchanged remainder after the product challenge: first every pack
coordinate, then eleven wire coordinates, the terminal χ check and β. -/
def tail (coupled : Bool) (claim : ChiClaim) (result : E × E) : Checks ChiClaim := do
  let mu := keccakInstanceWeights result.1
  let mut v := result.2
  let mut pack := []
  for (eq,i) in claim.pack.zipIdx do
    let (r,w) ← drawChi coupled (i == 0) false v (some eq)
    pack := pack ++ [r]
    v := w
  let mut localPt := []
  for _ in List.range 11 do
    let (r,w) ← drawChi coupled false true v none
    localPt := localPt ++ [r]
    v := w
  let a ← liftM VerifierProgram.readScalar
  let b ← liftM VerifierProgram.readScalar
  let d ← liftM VerifierProgram.readScalar
  let m ← claim.project claim.weights localPt
  liftM (VerifierProgram.require (v = m * (sumE mu*a+(sumE mu+b)*d)))
  liftM (VerifierProgram.grindProofOfWork (grindingBits 2))
  let beta ← liftM VerifierProgram.sampleChallenge
  return ⟨a+beta*(b+beta*d),mu,pack,localPt,some beta⟩

/-- This is an equality of the actual instruction programs, not merely an
agreement of values on honest transcripts. -/
theorem chiRound_eq (count depth : Nat) (coupled : Bool) (claim : ChiClaim) :
    chiRound count depth coupled claim = (do
      let result ← liftM (program count depth claim)
      tail coupled claim result) := by
  simp only [program,liftM_bind,liftM_pure,bind_assoc,pure_bind,chiRound,activeWeight,tail]
  congr 1

variable {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε : ENNReal}

/-- All coefficient words precede this challenge. A false projected target
can survive only when a wrong degree-46 polynomial agrees at the sampled xi.
The candidate-set premise is the standard pinned commitment interface. -/
noncomputable def specification (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L)
    (carry : β → Prop) (states : β → States) (packBits count depth : Nat) (claim : ChiClaim)
    (width : claim.mu.length = 16)
    (budget : (2 : ENNReal)⁻¹ ^ grindingBits (productBits-1) * ((L : ENNReal)*errE 46) ≤ ε) :
    Spec (program count depth claim)
      (Doomed C (fun candidate => claim.value = target (states candidate) packBits count depth claim ∧ carry candidate))
      (fun result h => Doomed C (fun candidate =>
        result.2 = (honestPolynomial (states candidate) packBits claim).eval result.1 ∧ carry candidate) h) ε 0 0 := by
  exact ProductProjection.specification stable size
    (fun coeff ↦ projection claim.mu coeff + ChiClaim.iota claim.weights depth (claim.pack.headD 0) *
      activeWeight claim.mu (claim.pack.drop 1) count = claim.value)
    _ carry _ (fun q ↦ honest_degree (states q) packBits claim)
    (fun q ↦ projection_check (states q) packBits count depth claim width) budget

end RCSModel.Soundness.KeccakProduct
end
