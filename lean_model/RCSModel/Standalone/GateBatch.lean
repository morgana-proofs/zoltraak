module

public import RCSModel.Standalone.Opening
public import RCSModel.Standalone.Bus
public import RCSModel.Standalone.Rounds

/-! The final R1CS and bus channel challenges of the executable gate verifier. The RMFE
path has already reduced the three Boolean operands to one scalar at this point. -/
@[expose] public section
namespace RCSModel.Standalone

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

def abc (v eq k : E) : VerifierProgram (List E) := do
  let a ← VerifierProgram.readScalar
  let b ← VerifierProgram.readScalar
  let c ← VerifierProgram.readScalar
  VerifierProgram.require (v = eq * (a*b + k*c))
  return [a,b,c]

structure ChannelReads where
  native : List E
  boolean : List E
  ports : List E
  /-- The earlier three Boolean weights and their claimed reduction, when RMFE is active. -/
  merged : Option (List E × E)

def GateResult.withChannels (g : GateResult) (target : E) (scales : List E) : GateResult :=
  { g with target, operands := { g.operands with scales } }

def GateResult.withSlot (g : GateResult) (slot : List E) : GateResult :=
  {g with operands := {g.operands with slot}}

def slotCorrection (s : Layout) (beta : E) (g : GateResult) (right : Bool) : E :=
  1+(1+beta)*s.activeSlots g.operands.slot g.instances g.components right

/-- After revealing both product-tree children, interpolate them at one common slot bit
and undo the inactive-slot offset to recover the L and R matrix claims. -/
def busChild (s : Layout) (beta : E) (g : GateResult) (r : ChannelReads) (left right : List E)
    (child : E) : GateResult × ChannelReads :=
  let g := g.withSlot (child::g.operands.slot)
  let port := fun side values ↦ multilinearEval values [child] + slotCorrection s beta g side
  (g,{r with ports := [port false left,port true right]})

def drawBusChild (s : Layout) (beta : E) (g : GateResult) (r : ChannelReads) (left right : List E) :
    VerifierProgram (GateResult × ChannelReads) := do
  return busChild s beta g r left right (← VerifierProgram.sampleChallenge)

/-- Challenges are consumed in the order native, Boolean (or RMFE scalar), send, receive. -/
def batchChannels (g : GateResult) (r : ChannelReads) : VerifierProgram GateResult := do
  let ns ← VerifierProgram.sampleChallenges 3
  let (bs,bv) ← match r.merged with
    | some (weights,w) => do
      let alpha ← VerifierProgram.sampleChallenge
      pure (weights.map (alpha * ·),alpha*w)
    | none => do
      let bs ← VerifierProgram.sampleChallenges 3
      pure (bs,dot bs r.boolean)
  let lr ← VerifierProgram.sampleChallenges 2
  return g.withChannels (dot ns r.native + bv + dot lr r.ports) (ns++bs++lr)

def batchBusChild (s : Layout) (beta : E) (g : GateResult) (r : ChannelReads) (l t : List E) :
    VerifierProgram GateResult := do
  let (out,reads) ← drawBusChild s beta g r l t
  batchChannels out reads

/-- Ordinary native operands and the last bus product, after the Boolean path has finished
its low-coordinate reduction. The remaining work is independent of the RMFE representation. -/
def gateTail (s : Layout) (f : Frontier) (g : GateResult) (n nativeEq p : E) (bit : List E)
    (merged : Option (List E × E)) : VerifierProgram GateResult := do
  let native ← abc n nativeEq 1
  let l ← VerifierProgram.readScalars 2
  let t ← VerifierProgram.readScalars 2
  let parent := g.instances ++ g.components ++ g.operands.slot
  VerifierProgram.require (p = eqEval parent f.point * (prodE l + f.mix * prodE t))
  batchBusChild s f.beta g ⟨native,bit,[],merged⟩ l t

/-- Finish the shared row reductions. Only the RMFE variant has four unbound low
instance coordinates at this point. It reduces all three claims on those coordinates. -/
def finishRows (s : Layout) (f : Frontier) (tau : LocalPoint) (st : RoundState)
    (an slot : List E) (endpoints : List (LocalPoint × E)) (bitEq kappa : E) (mu : List E) :
    VerifierProgram GateResult := do
  let value := st.target
  let bit ← abc (value.getD 1 0) bitEq kappa
  let (instances,n,p,merged,bitScales) ← if s.key.rmfe then do
    let scales ← VerifierProgram.sampleChallenges 3
    let (lowPoint,v) ← sharedLow ⟨value.getD 0 0,dot scales bit,value.getD 2 0⟩
    let w ← VerifierProgram.readScalar
    VerifierProgram.require (v.boolean = multilinearEval mu lowPoint * w)
    pure (lowPoint ++ st.high,v.native,v.bus,some w,scales)
  else pure (st.high,value.getD 0 0,value.getD 2 0,none,[])
  let nativeEq := eqEval tau.a an * eqEval tau.y instances * eqEval tau.z st.components
  let g : GateResult := ⟨0,instances,st.components,⟨an,an,slot,f.gamma,[]⟩,endpoints⟩
  gateTail s f g n nativeEq p bit (merged.map (bitScales, ·))

end RCSModel.Standalone
end
