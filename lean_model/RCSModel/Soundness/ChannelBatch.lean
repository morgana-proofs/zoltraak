module

public import RCSModel.Soundness.GateChannels
public import RCSModel.Standalone.GateBatch
public import RCSModel.Accumulator.RomSampling

/-! Actual coefficient draws at the end of the gate argument. In the ordinary case eight
operands are batched. In the RMFE case each of the two sides has already reduced the
three Boolean operands with the same earlier weights, leaving six independent scalars. -/

@[expose] public section
namespace RCSModel.Soundness.ChannelBatch

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Soundness.MatrixAction
open scoped ENNReal

def size (r : ChannelReads) : Nat := if r.merged.isSome then 6 else 8

/-- The same eight or six consecutive squeezes as `Standalone.batchChannels`. -/
def fromDraws (g : GateResult) (r : ChannelReads) (xs : List E) : GateResult :=
  let at' := fun i ↦ xs.getD i 0
  let ns := [at' 0,at' 1,at' 2]
  let (bs,bv,lr) := match r.merged with
    | none =>
      let bs := [at' 3,at' 4,at' 5]
      (bs,dot bs r.boolean,[at' 6,at' 7])
    | some (weights,v) =>
      let alpha := at' 3
      (weights.map (alpha * ·),alpha*v,[at' 4,at' 5])
  g.withChannels (dot ns r.native + bv + dot lr r.ports) (ns++bs++lr)

theorem program_eq (g : GateResult) (r : ChannelReads) :
    batchChannels g r = (VerifierProgram.sampleChallenges (size r) >>= fun xs ↦
      VerifierProgram.ret (fromDraws g r xs)) := by
  rcases r with ⟨native,boolean,ports,merged⟩
  cases merged with
  | none => rfl
  | some merged => cases merged; rfl

def errors (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (r : ChannelReads) :
    Fin (size r) → E := fun i ↦
  let h := channelValue s w g
  if i.val < 3 then r.native.getD i.val 0 - h (Fin.ofNat 8 i.val)
  else match r.merged with
    | none =>
      if i.val < 6 then r.boolean.getD (i.val-3) 0 - h (Fin.ofNat 8 i.val)
      else r.ports.getD (i.val-6) 0 - h (Fin.ofNat 8 i.val)
    | some (weights,v) =>
      if i.val = 3 then v - dot weights [h 3,h 4,h 5]
      else r.ports.getD (i.val-4) 0 - h (Fin.ofNat 8 (i.val+2))

def WellSized (r : ChannelReads) := ∀ weights v, r.merged = some (weights,v) → weights.length = 3

theorem channel_stable (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (t : E)
    (scales : List E) (i : Fin 8) :
    channelValue s w (g.withChannels t scales) i = channelValue s w g i := rfl

theorem resulting_channel (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult)
    (r : ChannelReads) (xs : List E) (i : Fin 8) :
    channelValue s w (fromDraws g r xs) i = channelValue s w g i := by
  rcases r with ⟨n,b,l,merged⟩
  cases merged with
  | none => rfl
  | some pair => cases pair; rfl

theorem dot_two (a b : E) (xs : List E) :
    dot [a,b] xs = a*xs.getD 0 0 + b*xs.getD 1 0 := by
  simp [TensorSemantics.dot_eq_sum_left,Finset.sum_range_succ]

theorem dot_three (a b c : E) (xs : List E) :
    dot [a,b,c] xs = a*xs.getD 0 0 + b*xs.getD 1 0 + c*xs.getD 2 0 := by
  simp [TensorSemantics.dot_eq_sum_left,Finset.sum_range_succ]

theorem sumEight (f : Fin 8 → E) :
    ∑ i, f i = f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+f 7)))))) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

theorem sumSix (f : Fin 6 → E) : ∑ i, f i = f 0+(f 1+(f 2+(f 3+(f 4+f 5)))) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

theorem ordinary_error (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult)
    (n b lr : List E) (xs : Fin 8 → E) :
    let r : ChannelReads := ⟨n,b,lr,none⟩
    let out := fromDraws g r (List.ofFn xs)
    out.target - (∑ i : Fin 8, out.operands.scales.getD i.val 0 * channelValue s w out i) =
      Batching.linear (errors s w g r) xs := by
  dsimp only
  simp only [resulting_channel]
  let h := channelValue s w g
  change _ = ∑ i : Fin 8, xs i * errors s w g ⟨n,b,lr,none⟩ i
  rw [sumEight (fun i : Fin 8 ↦ xs i * errors s w g ⟨n,b,lr,none⟩ i),sumEight]
  change dot [xs 0,xs 1,xs 2] n + dot [xs 3,xs 4,xs 5] b + dot [xs 6,xs 7] lr -
    (xs 0*h 0+(xs 1*h 1+(xs 2*h 2+(xs 3*h 3+(xs 4*h 4+(xs 5*h 5+(xs 6*h 6+xs 7*h 7))))))) =
    xs 0*(n.getD 0 0-h 0)+(xs 1*(n.getD 1 0-h 1)+(xs 2*(n.getD 2 0-h 2)+
    (xs 3*(b.getD 0 0-h 3)+(xs 4*(b.getD 1 0-h 4)+(xs 5*(b.getD 2 0-h 5)+
    (xs 6*(lr.getD 0 0-h 6)+xs 7*(lr.getD 1 0-h 7)))))))
  rw [dot_three,dot_three,dot_two]
  ring

theorem merged_error (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult)
    (n b lr weights : List E) (v : E) (width : weights.length = 3) (xs : Fin 6 → E) :
    let r : ChannelReads := ⟨n,b,lr,some (weights,v)⟩
    let out := fromDraws g r (List.ofFn xs)
    out.target - (∑ i : Fin 8, out.operands.scales.getD i.val 0 * channelValue s w out i) =
      Batching.linear (errors s w g r) xs := by
  obtain ⟨b₀,b₁,b₂,rfl⟩ := List.length_eq_three.mp width
  dsimp only
  simp only [resulting_channel]
  let h := channelValue s w g
  change _ = ∑ i : Fin 6, xs i * errors s w g ⟨n,b,lr,some ([b₀,b₁,b₂],v)⟩ i
  rw [sumSix (fun i : Fin 6 ↦ xs i * errors s w g ⟨n,b,lr,some ([b₀,b₁,b₂],v)⟩ i),sumEight]
  change dot [xs 0,xs 1,xs 2] n + xs 3*v + dot [xs 4,xs 5] lr -
    (xs 0*h 0+(xs 1*h 1+(xs 2*h 2+(xs 3*b₀*h 3+(xs 3*b₁*h 4+(xs 3*b₂*h 5+
    (xs 4*h 6+xs 5*h 7))))))) =
    xs 0*(n.getD 0 0-h 0)+(xs 1*(n.getD 1 0-h 1)+(xs 2*(n.getD 2 0-h 2)+
    (xs 3*(v-dot [b₀,b₁,b₂] [h 3,h 4,h 5])+
    (xs 4*(lr.getD 0 0-h 6)+xs 5*(lr.getD 1 0-h 7)))))
  rw [dot_three,dot_two,dot_three]
  change _ = xs 0*(n.getD 0 0-h 0)+(xs 1*(n.getD 1 0-h 1)+(xs 2*(n.getD 2 0-h 2)+
    (xs 3*(v-(b₀*h 3+b₁*h 4+b₂*h 5))+(xs 4*(lr.getD 0 0-h 6)+xs 5*(lr.getD 1 0-h 7)))))
  ring

end RCSModel.Soundness.ChannelBatch
end
