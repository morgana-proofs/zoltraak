module

public import RCSModel.Soundness.KeccakSharedFamilies

/-! The final slot of the joint ordinary/χ sumcheck. Its index follows the
actual message vector, including any inactive ordinary claims. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakSharedSlot

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open RCSModel.Standalone RCSModel.VerifierProgramLogic
open SharedStep SharedMessages SharedChallenge SharedCertificate KeccakSharedFamilies

def chiIndex (s : RoundState) (chi : Option (E × Option E)) : Indices s chi :=
  ⟨((liveFlags s).zip s.target).length,by simp [descriptors]⟩

private theorem last {α : Type} (xs : List α) (v fallback : α) :
    (xs++[v]).getD xs.length fallback = v := by
  induction xs with
  | nil => rfl
  | cons head tail ih => simpa only [List.cons_append,List.length_cons,List.getD_cons_succ] using ih

theorem descriptor_chi (s : RoundState) (chi : Option (E × Option E)) :
    descriptor s chi (chiIndex s chi) = chiDescriptor chi := by
  simpa only [descriptor,chiIndex,descriptors,List.length_map] using
    last (((liveFlags s).zip s.target).map ordinaryDescriptor) (chiDescriptor chi) (.inactive,0)

theorem reported_chi (s : RoundState) (v : E) (mode : Option E)
    (data : List (List E) × List E) (actual : PossibleReturn (readPhase s (some (v,mode))) data) :
    reported s (some (v,mode)) data (chiIndex s (some (v,mode))) = listPoly data.2 := by
  have sizes := (metadata s (some (v,mode)) data actual).length_eq
  simp only [descriptors,replies,List.length_append,List.length_singleton,List.length_map,
    Nat.add_left_inj] at sizes
  simp only [reported,chiIndex,replies,sizes,last,chiReply,Option.isSome_some,ite_true]

/-- At a packed-instance step the first relation of the paired certificate
evaluates the real Keccak sumcheck family. -/
theorem pack_before {β : Type} (s : RoundState) (v : E) (states : β → States)
    (packBits : Nat) (xi : E) (weights point bound : List E) (short : bound.length < point.length)
    (honest : β → Indices s (some (v,some point[bound.length])) → Polynomial E) (carry : β → Prop)
    (candidate : β) (real : honest candidate (chiIndex s _) =
      packPolynomial (states candidate) packBits xi weights point bound short)
    (alive : Alive s _ honest carry candidate) :
    v = KeccakPacking.family (states candidate) packBits xi weights point bound := by
  have relation := alive.1 (chiIndex s _)
  rw [descriptor_chi,real] at relation
  exact (pack_relation _ _ _ _ _ _ short v).mp relation

theorem pack_after {β : Type} (s : RoundState) (v r : E) (states : β → States)
    (packBits : Nat) (xi : E) (weights point bound : List E) (short : bound.length < point.length)
    (honest : β → Indices s (some (v,some point[bound.length])) → Polynomial E) (carry : β → Prop)
    (candidate : β) (real : honest candidate (chiIndex s _) =
      packPolynomial (states candidate) packBits xi weights point bound short)
    (data : List (List E) × List E) (actual : PossibleReturn (readPhase s (some (v,some point[bound.length]))) data)
    (next : Next s _ data honest carry r candidate) :
    polyEval data.2 r = KeccakPacking.family (states candidate) packBits xi weights point (bound++[r]) := by
  have agrees := next.1 (chiIndex s _)
  rwa [reported_chi _ _ _ _ actual,real,eval_listPoly,pack_eval] at agrees

theorem wire_before {β : Type} (s : RoundState) (v : E) (states : β → States)
    (packBits : Nat) (xi : E) (weights pack bound : List E) (short : bound.length < 11)
    (honest : β → Indices s (some (v,none)) → Polynomial E) (carry : β → Prop)
    (candidate : β) (real : honest candidate (chiIndex s _) =
      wirePolynomial (states candidate) packBits xi weights pack bound short)
    (alive : Alive s _ honest carry candidate) :
    v = FX (states candidate) packBits xi weights (KeccakPacking.rotate pack) bound := by
  have relation := alive.1 (chiIndex s _)
  rw [descriptor_chi,real] at relation
  exact (wire_relation _ _ _ _ _ _ short v).mp relation

theorem wire_after {β : Type} (s : RoundState) (v r : E) (states : β → States)
    (packBits : Nat) (xi : E) (weights pack bound : List E) (short : bound.length < 11)
    (honest : β → Indices s (some (v,none)) → Polynomial E) (carry : β → Prop)
    (candidate : β) (real : honest candidate (chiIndex s _) =
      wirePolynomial (states candidate) packBits xi weights pack bound short)
    (data : List (List E) × List E) (actual : PossibleReturn (readPhase s (some (v,none))) data)
    (next : Next s _ data honest carry r candidate) :
    polyEval data.2 r = FX (states candidate) packBits xi weights (KeccakPacking.rotate pack) (bound++[r]) := by
  have agrees := next.1 (chiIndex s _)
  rwa [reported_chi _ _ _ _ actual,real,eval_listPoly,wire_eval] at agrees

end RCSModel.Soundness.KeccakSharedSlot
end
