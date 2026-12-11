module

public import RCSModel.Soundness.KeccakInputSumcheck
public import RCSModel.Soundness.EndpointBatch

/-! The scalar read and final projection used by the exceptional component.
Every resulting endpoint has the exact error function consumed by tiled
opening and both endpoints concern the same candidate word table. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakInput

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone KeccakOutput KeccakEndpoints KeccakCoupled
open scoped ENNReal

def inputPoint (s : Standalone.Layout) (p : Prefix) (c : ChiClaim) (pt : List E) : LocalPoint :=
  let m := min 4 (log2Ceil p.count)
  statePoint s p.id (pt.take m ++ c.pack.drop 1) (pt.drop m) (c.pack.headD 0) false

def EndpointsFit (s : Standalone.Layout) (words : Nat → UInt64) (ends : List (LocalPoint × E)) : Prop :=
  ∀ i, Opening.endpointError s words ends i = 0

theorem input_value {s : Standalone.Layout} (valid : s.valid = true) (keyOk : s.key.admissible = true)
    (words : Nat → UInt64) (p : Prefix) {cmp : Component} {count : UInt32}
    (selected : Active s p.id cmp count) (num : p.count = count.toNat)
    (c : ChiClaim) (shape : KeccakTerminal.Shape (log2Ceil p.count-4) c)
    (half : E) (high pt : List E) (pack : c.pack = half::high)
    (len : pt.length = min 4 (log2Ceil p.count)+11) :
    let m := min 4 (log2Ceil p.count)
    summand m c.mu c.weights high half (initial s words p.id) pt =
      multilinearEval (c.mu.take (2^m)) (pt.take m) *
        dot c.weights ((eqKernel (pt.drop m)).take 1600) * Opening.endpointRead s words (inputPoint s p c pt) := by
  let m := min 4 (log2Ceil p.count)
  let low := pt.take m
  let wire := pt.drop m
  have llen : low.length = m := by simp [low,len,m]
  have wlen : wire.length = 11 := by simp [wire,len,m]
  have hlen : high.length = log2Ceil p.count-4 := by simpa only [pack,List.length_cons,Nat.add_left_inj]
    using shape.2.1
  have bound : 2^m ≤ c.mu.length := by
    rw [shape.1]; exact Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.min_le_left _ _)
  have inside : low.length+high.length ≤ s.header.instanceBits.toNat := by
    have := selected.fitsInstance
    rw [← num] at this
    simp only [llen,hlen,m]
    omega
  have witness := read_eq_endpoint valid keyOk words selected.component selected.keccak low high wire half wlen
    selected.fitsWire inside selected.fitsId
  have weights := linear_native m c.mu c.weights low wire llen wlen bound shape.weights_length
  change linear m c.mu c.weights pt * read m high half (initial s words p.id) pt = _
  rw [show pt = low++wire from (List.take_append_drop m pt).symm,weights,← llen,witness]
  simp only [inputPoint,← show m = min 4 (log2Ceil p.count) from rfl,← llen,List.take_left,List.drop_left,
    pack,List.drop_succ_cons,List.drop_zero,List.headD_cons]

def closing (s : Standalone.Layout) (p : Prefix) (c : ChiClaim) (st : RoundState) :
    VerifierProgram (List (LocalPoint × E) × RoundState) := do
  let m := min 4 (log2Ceil p.count)
  let (pt,v) ← sumcheck c.value 3 (List.replicate (m+11) none)
  let wire := pt.drop m
  let input ← VerifierProgram.readScalar
  let (factor,next) ← (c.project c.weights wire).run st
  VerifierProgram.require (v = multilinearEval (c.mu.take (2^m)) (pt.take m) * factor * input)
  return ([p.output,(inputPoint s p c pt,input)],next)

theorem base_run (s : Standalone.Layout) (p : Prefix) (st : RoundState) :
    (base s p).run st = ((chiRound p.count 0 true p.claim).run st >>= fun out ↦ closing s p out.1 out.2) := by
  simp only [base,StateT.run_bind,StateT.run_liftM,StateT.run_pure,bind_assoc,pure_bind,closing,inputPoint]

end RCSModel.Soundness.KeccakInput
end
