module

public import RCSModel.Recursive.ComponentsCalls
public import RCSModel.Recursive.ComponentsEvents
public import RCSModel.XMSS.Chains
public import RCSModel.XMSS.SpongePermutation

/-! Recover the actual typed visits reached by Winternitz calls. The confinement
check scans every receipt of the compiled program, including the Keccak receipt. -/
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

structure ChainCallees (source : CheckedProgram) where
  step : ∀ p : Fin 3, ProgramCallPolicy source (4+p.val).toUInt64 [(4+p.val,0)]
  done : ProgramCallPolicy source 7 [(7,0)]
  short : ProgramCallPolicy source 17 [(17,0)]
  keccak : ProgramCallPolicy source 19 [(19,0)]

def checkChainCallees (source : CheckedProgram) : Except String (ChainCallees source) := do
  let a ← checkProgramCalls source 4 [(4,0)]
  let b ← checkProgramCalls source 5 [(5,0)]
  let c ← checkProgramCalls source 6 [(6,0)]
  let step (p : Fin 3) : ProgramCallPolicy source (4+p.val).toUInt64 [(4+p.val,0)] := by
    by_cases h : p=0
    · subst p; exact a
    by_cases h' : p=1
    · subst p; exact b
    have last : p=2 := Fin.ext (by
      have : p.val ≠ 0 := fun e ↦ h (Fin.ext e)
      have : p.val ≠ 1 := fun e ↦ h' (Fin.ext e)
      change p.val=2
      omega)
    subst p
    exact c
  return ⟨step,← checkProgramCalls source 7 [(7,0)],
    ← checkProgramCalls source 17 [(17,0)],← checkProgramCalls source 19 [(19,0)]⟩

structure PathCallees (source : CheckedProgram) where
  step : ProgramCallPolicy source 11 [(11,0)]
  done : ProgramCallPolicy source 12 [(12,0)]

def checkPathCallees (source : CheckedProgram) : Except String (PathCallees source) := do
  return ⟨← checkProgramCalls source 11 [(11,0)],← checkProgramCalls source 12 [(12,0)]⟩

structure WotsCallees (source : CheckedProgram) where
  entry : ProgramCallPolicy source 8 [(8,0)]
  block : ProgramCallPolicy source 9 [(9,0)]
  done : ProgramCallPolicy source 10 [(10,0)]

def checkWotsCallees (source : CheckedProgram) : Except String (WotsCallees source) := do
  return ⟨← checkProgramCalls source 8 [(8,0)],← checkProgramCalls source 9 [(9,0)],
      ← checkProgramCalls source 10 [(10,0)]⟩

/-- A locally valid matching visit whose outgoing messages occur in the same trace. -/
def Called {source : CheckedProgram} (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (target : AbstractPermCS.Component (Message source.data.config.bus_words))
    (first : 0 < target.n_receive) (message : Message source.data.config.bus_words) : Prop :=
  ∃ ports, target.relation ports ∧ ports.receive ⟨0,first⟩ = message ∧
    ∀ slot, TraceSent trace (ports.send slot)

theorem called_of_send {source : CheckedProgram}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (boundary : statement.publicReceive = 0) (width : 2 ≤ source.data.config.bus_words)
    (id : Nat) (target : AbstractPermCS.Component (Message source.data.config.bus_words))
    (first : 0 < target.n_receive) (callee : ProgramCallPolicy source id.toUInt64 [(id,0)])
    (identity : ∀ i : Fin source.toConcrete.n_components, i.val=id → source.toConcrete.toAbstract i=target)
    (m : Message source.data.config.bus_words) (sent : TraceSent trace m)
    (tag : m ⟨0,by omega⟩ = 0) (key : m ⟨1,by omega⟩ = id.toUInt64) :
    Called trace target first m := by
  obtain ⟨sender,visit,port,eq⟩ := sent
  obtain ⟨actual,observed,input,matched⟩ := receive_of_send trace valid boundary sender visit port
  rw [eq] at matched
  have allowed := callee.allowed width actual (trace.ports actual observed) (valid.1 actual observed) input
    ((congrFun matched _).trans tag) ((congrFun matched _).trans key)
  simp only [List.mem_singleton,Prod.mk.injEq] at allowed
  let same := identity actual allowed.1
  let ports := AbstractPermCS.Component.castPorts same (trace.ports actual observed)
  refine ⟨ports,AbstractPermCS.Component.castPorts_relation same _ (valid.1 actual observed),?_,?_⟩
  · have received := AbstractPermCS.Component.castPorts_receive same (trace.ports actual observed) input
    have zero : Fin.cast (congrArg AbstractPermCS.Component.n_receive same) input = ⟨0,first⟩ := Fin.ext allowed.2
    rw [zero] at received
    exact received.trans matched
  · intro slot
    exact ⟨actual,observed,Fin.cast (congrArg AbstractPermCS.Component.n_send same).symm slot,rfl⟩

theorem keccakCall_of_send {source : CheckedProgram} (sponges : CertifiedSponges source)
    (callees : ChainCallees source) (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace) (boundary : statement.publicReceive=0)
    (fits : 52 ≤ source.data.config.bus_words) (m : Message source.data.config.bus_words)
    (sent : TraceSent trace m) (tag : m ⟨0,by omega⟩ = 0) (key : m ⟨1,by omega⟩=19) : KeccakCall fits m := by
  have identity (i : Fin source.toConcrete.n_components) (hi : i.val=19) :
      source.toConcrete.toAbstract i = keccakComponent 19 fits := by
    have found : source.data.components[i.val]? = some .keccak := by simpa only [hi] using sponges.permutation
    obtain ⟨bound,same⟩ := source.component_eq_keccak i found
    unfold Program.toAbstract
    rw [same]
    simp [UInt64.ofNatLT_eq_ofNat,hi]
  obtain ⟨ports,ok,receipt,_⟩ := called_of_send trace valid boundary (by omega) 19 _ (by change 0<1; decide)
    callees.keccak identity m sent tag key
  obtain ⟨input,output,permutation,encoding⟩ := ok
  exact ⟨input,output,permutation,receipt.symm.trans encoding⟩

end RCSModel.XMSS.Production
end
