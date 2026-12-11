module

public import RCSModel.Soundness.KeccakProjection
public import RCSModel.Soundness.KeccakPacking
public import RCSModel.Soundness.ProgramSpec

/-! The native χ terminal check and one β challenge. Native packed weights
are already proved equal to the donor's batched linear-map weights. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakTerminal

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone RCSModel.Soundness.KeccakPacking
open scoped ENNReal

private theorem dot_comm (left right : List E) : dot left right = dot right left := by
  unfold dot
  have same : List.zipWith (· * ·) left right = List.zipWith (· * ·) right left :=
    List.zipWith_comm_of_comm mul_comm
  rw [same]

def TrueClaim (states : States) (packBits : Nat) (claim : ChiClaim) : Prop :=
  claim.value = claimSum states packBits (rotate claim.pack) claim.mu claim.weights

def next (xi beta : E) (pack point operands : List E) : ChiClaim :=
  ⟨operands.getD 0 0+beta*(operands.getD 1 0+beta*operands.getD 2 0),
    keccakInstanceWeights xi,pack,point,some beta⟩

def Shape (packBits : Nat) (claim : ChiClaim) : Prop :=
  claim.mu.length = 16 ∧ claim.pack.length = packBits+1 ∧ claim.output.length = 11

theorem Shape.weights_length {packBits : Nat} {claim : ChiClaim} (shape : Shape packBits claim) :
    claim.weights.length = 1600 := KeccakWeights.weights_length claim shape.2.2

theorem next_shape (xi beta : E) (pack point operands : List E) (packBits : Nat)
    (packed : pack.length = packBits+1) (width : point.length = 11) :
    Shape packBits (next xi beta pack point operands) := by
  exact ⟨keccakInstanceWeights_length xi,packed,width⟩

def program (xi : E) (weights pack point : List E) (value : E) : VerifierProgram ChiClaim := do
  let operands ← VerifierProgram.readScalars 3
  VerifierProgram.require (value = dot weights ((eqKernel point).take 1600) *
    (sumE (keccakInstanceWeights xi)*operands.getD 0 0+
      (sumE (keccakInstanceWeights xi)+operands.getD 1 0)*operands.getD 2 0))
  VerifierProgram.grindProofOfWork (grindingBits 2)
  let beta ← VerifierProgram.sampleChallenge
  return next xi beta pack point operands

theorem returned_shape (xi : E) (weights pack point : List E) (value : E) (packBits : Nat)
    (packed : pack.length = packBits+1) (width : point.length = 11) (claim : ChiClaim)
    (returned : RCSModel.VerifierProgramLogic.PossibleReturn (program xi weights pack point value) claim) :
    Shape packBits claim := by
  open RCSModel.VerifierProgramLogic in
    simp only [program,possible_bind_iff] at returned
  obtain ⟨operands,_,_,_,_,_,beta,_,last⟩ := returned
  cases last
  exact next_shape xi beta pack point operands packBits packed width

/-- The literal terminal block of `chiRound`, isolated without changing its
three scalar reads or the linear claim recorded in the state. -/
def nativeTerminal (claim : ChiClaim) (xi : E) (pack point : List E) (value : E) : Checks ChiClaim := do
  let a ← liftM VerifierProgram.readScalar
  let b ← liftM VerifierProgram.readScalar
  let d ← liftM VerifierProgram.readScalar
  let m ← claim.project claim.weights point
  liftM (VerifierProgram.require (value = m *
    (sumE (keccakInstanceWeights xi)*a+(sumE (keccakInstanceWeights xi)+b)*d)))
  liftM (VerifierProgram.grindProofOfWork (grindingBits 2))
  let beta ← liftM VerifierProgram.sampleChallenge
  return ⟨a+beta*(b+beta*d),keccakInstanceWeights xi,pack,point,some beta⟩

/-- With no deferred advice, the deployed terminal is the proved scalar
program, and its sole possible state effect is recording the same map claim. -/
theorem nativeTerminal_eq (claim : ChiClaim) (xi : E) (pack point : List E) (value : E)
    (state : RoundState) (native : state.advice = none) :
    (nativeTerminal claim xi pack point value).run state = do
      let result ← program xi claim.weights pack point value
      return (result,KeccakProjection.record claim point
        (dot claim.weights ((eqKernel point).take 1600)) state) := by
  simp only [nativeTerminal,program,VerifierProgram.readScalars,StateT.run_bind,
    StateT.run_liftM,bind_assoc,pure_bind]
  congr 1
  funext a
  congr 1
  funext b
  congr 1
  funext d
  rw [KeccakProjection.project_computed claim claim.weights point state native]
  simp only [StateT.run_pure,VerifierProgram.bind_eq,VerifierProgram.ret_bind,
    VerifierProgram.pure_eq,next,List.getD_cons_zero,List.getD_cons_succ]

theorem terminal_check (states : States) (packBits : Nat) (xi : E) (weights pack point operands : List E)
    (value : E) (pointWidth : point.length = 11) (weightWidth : weights.length = 1600)
    (honest : operands.getD 0 0 = Tk states packBits xi (rotate pack) 0 point ∧
      operands.getD 1 0 = Tk states packBits xi (rotate pack) 1 point ∧
      operands.getD 2 0 = Tk states packBits xi (rotate pack) 2 point)
    (checked : value = dot weights ((eqKernel point).take 1600) *
      (sumE (keccakInstanceWeights xi)*operands.getD 0 0+
        (sumE (keccakInstanceWeights xi)+operands.getD 1 0)*operands.getD 2 0)) :
    value = phi states packBits xi weights (rotate pack) point := by
  apply final_check states packBits xi weights (rotate pack) point value operands pointWidth weightWidth honest
  rw [dot_comm]
  exact checked.symm

theorem next_true (states : States) (packBits : Nat) (xi beta : E) (pack point operands : List E)
    (pointWidth : point.length = 11) :
    TrueClaim states packBits (next xi beta pack point operands) ↔
      operands.getD 0 0+beta*(operands.getD 1 0+beta*operands.getD 2 0) =
        Tk states packBits xi (rotate pack) 0 point+
          beta*(Tk states packBits xi (rotate pack) 1 point+beta*Tk states packBits xi (rotate pack) 2 point) := by
  unfold TrueClaim
  rw [KeccakWeights.weights_beta (next xi beta pack point operands) beta rfl pointWidth]
  simp only [next]
  rw [← batch_eq states packBits xi (rotate pack) point pointWidth beta]

variable {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε T : ENNReal}

/-- The real terminal A/B/C check and β transition. All linear computation is
native; a subsequent deferred-advice variant must discharge the same scalar. -/
noncomputable def specification (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L)
    (carry : β → Prop) (states : β → States) (packBits : Nat) (xi : E)
    (weights pack point : List E) (value : E) (pointWidth : point.length = 11) (weightWidth : weights.length = 1600)
    (budget : (L : ENNReal)*errE 2+T ≤ ε) :
    Spec (program xi weights pack point value)
      (Doomed C (fun candidate => value = phi (states candidate) packBits xi weights (rotate pack) point ∧ carry candidate))
      (fun claim h => Doomed C (fun candidate => TrueClaim (states candidate) packBits claim ∧ carry candidate) h) ε 0 T := by
  unfold program
  refine (doomReadN (T := if grindingBits 2 = 0 then (L : ENNReal)*errE 2+T else 0)
    stable _ (grindLead_le' _ budget) 2).bind' fun operands => ?_
  refine (Spec.require
    (Pre := fun h => operands.length = 3 ∧ Doomed C (fun candidate =>
      value = phi (states candidate) packBits xi weights (rotate pack) point ∧ carry candidate) h)
    (Post := fun _ h => Doomed C (fun candidate =>
      (operands.getD 0 0 = Tk (states candidate) packBits xi (rotate pack) 0 point ∧
       operands.getD 1 0 = Tk (states candidate) packBits xi (rotate pack) 1 point ∧
       operands.getD 2 0 = Tk (states candidate) packBits xi (rotate pack) 2 point) ∧ carry candidate) h)
    (fun _ before checked => before.2.mono fun candidate ⟨honest,kept⟩ =>
      ⟨terminal_check (states candidate) packBits xi weights pack point operands value pointWidth weightWidth honest checked,kept⟩)).bind' fun _ => ?_
  refine (((doomGrind stable _ True (grindingBits 2) (discount_le _ budget)).mono
    (fun _ doom => ⟨trivial,doom⟩) (fun _ _ result => result.2) le_rfl le_rfl le_rfl).bind' fun _ => ?_)
  refine (doomSample stable size _
    (fun beta candidate =>
      operands.getD 0 0+beta*(operands.getD 1 0+beta*operands.getD 2 0) =
        Tk (states candidate) packBits xi (rotate pack) 0 point+
          beta*(Tk (states candidate) packBits xi (rotate pack) 1 point+
            beta*Tk (states candidate) packBits xi (rotate pack) 2 point) ∧ carry candidate)
    (errE 2) (fun candidate wrong => ?_)).bind' fun beta => ?_
  · by_cases kept : carry candidate
    · exact (avgE_mono fun beta => indE_mono fun equal => equal.1).trans
        (quad_escape fun honest => wrong ⟨honest,kept⟩)
    · exact (avgE_mono fun beta => indE_mono (q := False) fun equal => kept equal.2).trans
        ((avgE_le_of_le fun beta => (indE_of_not not_false).le).trans zero_le)
  · exact (Spec.ret (next xi beta pack point operands)).mono
      (fun _ doomed => doomed.mono fun candidate ⟨truth,kept⟩ =>
        ⟨(next_true (states candidate) packBits xi beta pack point operands pointWidth).mp truth,kept⟩)
      (fun _ _ h => h) le_rfl le_rfl le_rfl

end RCSModel.Soundness.KeccakTerminal
end
