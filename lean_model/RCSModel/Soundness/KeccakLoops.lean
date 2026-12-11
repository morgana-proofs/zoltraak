module

public import RCSModel.Soundness.KeccakPositions

/-! Exact correspondence between the native imperative pack/wire loops and
the recursive sumcheck programs used by the adaptive specifications. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakLoops

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open RCSModel.Standalone

def packLoop (pairs : List (E × Nat)) (value : E) (point : List E) : Checks (E × List E) :=
  forIn pairs (value,point) fun (eq,i) (v,point) => do
    let (r,w) ← drawChi false (i == 0) false v (some eq)
    return .yield (w,point++[r])

theorem packLoop_eq (pairs : List (E × Nat)) (value : E) (point : List E) :
    packLoop pairs value point = do
      let (v,coordinates) ← liftM (keccakPackRounds (pairs.map Prod.fst) value)
      return (v,point++coordinates) := by
  induction pairs generalizing value point with
  | nil => simp only [packLoop,List.forIn_nil,List.map_nil,keccakPackRounds,
      liftM_pure,pure_bind,List.append_nil]
  | cons pair rest ih =>
    rcases pair with ⟨eq,i⟩
    simp only [packLoop,List.forIn_cons,drawChi,Bool.not_false,Bool.true_or,ite_true,
      bind_assoc,pure_bind,List.map_cons,keccakPackRounds,liftM_bind,liftM_pure]
    congr 1
    funext coefficients
    congr 1
    funext challenge
    simpa only [packLoop,drawChi,Bool.not_false,Bool.true_or,ite_true,Option.isSome_some,
      bind_assoc,pure_bind,List.append_assoc,List.singleton_append] using
      ih (polyEval coefficients challenge) (point++[challenge])

def positionLoop (indices : List Nat) (value : E) (point : List E) : Checks (E × List E) :=
  forIn indices (value,point) fun _ (v,point) => do
    let (r,w) ← drawChi false false true v none
    return .yield (w,point++[r])

theorem positionLoop_eq (indices : List Nat) (value : E) (point : List E) :
    positionLoop indices value point = do
      let (coordinates,v) ← liftM (sumcheck value 4 (List.replicate indices.length none))
      return (v,point++coordinates) := by
  induction indices generalizing value point with
  | nil => simp only [positionLoop,List.forIn_nil,List.length_nil,List.replicate_zero,sumcheck,
      liftM_pure,pure_bind,List.append_nil]
  | cons i rest ih =>
    simp only [positionLoop,List.forIn_cons,drawChi,Bool.not_false,Bool.true_or,ite_true,
      bind_assoc,pure_bind,List.length_cons,List.replicate_succ,sumcheck,
      liftM_bind,liftM_pure]
    congr 1
    funext coefficients
    congr 1
    funext challenge
    change positionLoop rest (polyEval coefficients challenge) (point++[challenge]) = _
    rw [ih]
    simp only [List.append_assoc,List.singleton_append]

/-- The native loops are exactly the two recursive reductions. This statement
preserves the whole state monad, including the deferred matrix-record effect. -/
theorem tail_eq (claim : ChiClaim) (result : E × E) :
    KeccakProduct.tail false claim result = (do
      let packed ← liftM (keccakPackRounds claim.pack result.2)
      let localPoint ← liftM (sumcheck packed.1 4 (List.replicate 11 none))
      KeccakTerminal.nativeTerminal claim result.1 packed.2 localPoint.1 localPoint.2) := by
  change (do
    let packed ← packLoop claim.pack.zipIdx result.2 []
    let localPoint ← positionLoop (List.range 11) packed.1 []
    KeccakTerminal.nativeTerminal claim result.1 packed.2 localPoint.2 localPoint.1) = _
  simp only [packLoop_eq,positionLoop_eq,List.zipIdx_map_fst,List.length_range,
    bind_assoc,pure_bind,List.nil_append]

theorem tail_run (claim : ChiClaim) (result : E × E) (state : RoundState)
    (native : state.advice = none) :
    (KeccakProduct.tail false claim result).run state = do
      let packed ← keccakPackRounds claim.pack result.2
      let localPoint ← sumcheck packed.1 4 (List.replicate 11 none)
      let next ← KeccakTerminal.program result.1 claim.weights packed.2 localPoint.1 localPoint.2
      return (next,KeccakProjection.record claim localPoint.1
        (dot claim.weights ((eqKernel localPoint.1).take 1600)) state) := by
  rw [tail_eq]
  simp only [StateT.run_bind,StateT.run_liftM,bind_assoc,pure_bind]
  apply congrArg (fun f => (keccakPackRounds claim.pack result.2).bind f)
  funext packed
  apply congrArg (fun f => (sumcheck packed.1 4 (List.replicate 11 none)).bind f)
  funext localPoint
  exact KeccakTerminal.nativeTerminal_eq claim result.1 packed.2 localPoint.1 localPoint.2 state native

end RCSModel.Soundness.KeccakLoops
end
