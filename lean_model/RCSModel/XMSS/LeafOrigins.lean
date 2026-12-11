module

public import RCSModel.AbstractPermCS.Occurrences
public import RCSModel.XMSS.Certificates
public import RCSModel.Recursive.ComponentsCalls

/-! Source-matrix certificates for the calls that advance a WOTS leaf sponge.
The same static port-table check used for receivers applies to a sender
table. The soundness proof uses the original component's send equations. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

def CallOrigins (program : CheckedProgram) (callee : UInt64) (allowed : List (Nat × Nat)) : Type :=
  ∀ i : Fin program.data.components.size, match program.data.components[i.val] with
    | .r1cs data => R1csCallPolicy {data with receives := data.sends} i.val callee allowed
    | .keccak => PUnit

def checkCallOrigins (program : CheckedProgram) (callee : UInt64) (allowed : List (Nat × Nat)) :
    Except String (CallOrigins program callee allowed) := do
  let checks (i : Fin program.data.components.size) : Except String (match program.data.components[i.val] with
    | .r1cs data => R1csCallPolicy {data with receives := data.sends} i.val callee allowed
    | .keccak => PUnit) := match program.data.components[i.val] with
    | .r1cs data => checkR1csCalls {data with receives := data.sends} i.val callee allowed
    | .keccak => .ok .unit
  if ok : ∀ i, (checks i).isOk then
    return fun i => (checks i).toOption.get (by
      have passed := ok i
      cases result : checks i <;> simp_all [Except.isOk,Except.toBool,Except.toOption])
  else throw s!"unexpected sender for WOTS leaf call {callee}"

theorem CallOrigins.allowed {program : CheckedProgram} {callee allowed}
    (policy : CallOrigins program callee allowed) (width : 2 ≤ program.data.config.bus_words)
    {trace : AbstractPermCS.Trace program.toConcrete.toAbstract} {statement}
    (valid : AbstractPermCS.Satisfies program.toConcrete.toAbstract statement trace)
    (o : AbstractPermCS.SendOccurrence trace)
    (tag : o.message ⟨0,by omega⟩=0) (key : o.message ⟨1,by omega⟩=callee) :
    (o.1.val,o.2.2.val) ∈ allowed := by
  obtain ⟨id,visit,slot⟩ := o
  have ok := policy id
  have bound : id.val < program.data.components.size := id.isLt
  cases raw : program.data.components[id.val] with
  | r1cs c =>
    have src := (Array.getElem?_eq_getElem bound).trans (congrArg some raw)
    have identity := abstract_component_eq program id c src
    let p := AbstractPermCS.Component.castPorts identity (trace.ports id visit)
    let s := Fin.cast (congrArg AbstractPermCS.Component.n_send identity) slot
    have good := AbstractPermCS.Component.castPorts_relation identity (trace.ports id visit) (valid.1 id visit)
    have same := AbstractPermCS.Component.castPorts_send identity (trace.ports id visit) slot
    have typed : R1csCallPolicy {c with receives := c.sends} id.val callee allowed := by
      simpa only [raw] using ok
    rcases typed s with location | excluded
    · exact location.down
    · obtain ⟨frame,_,_,sent,_⟩ := good
      have eqn (word : Fin program.data.config.bus_words) : evalWord (c.sends[s].getD word.val (.constant 0)) frame.toField =
          word_to_F128 (p.send s word) := congrFun sent (s,word)
      cases excluded with
      | tag e => exact False.elim (e.sound frame _ (eqn ⟨0,by omega⟩) ((congrFun same _).trans tag))
      | key e => exact False.elim (e.sound frame _ (eqn ⟨1,by omega⟩) ((congrFun same _).trans key))
  | keccak =>
    have src := (Array.getElem?_eq_getElem bound).trans (congrArg some raw)
    obtain ⟨fits,ident⟩ := program.component_eq_keccak id src
    have zero : (program.toConcrete.toAbstract id).n_send = 0 := by
      unfold Program.toAbstract
      rw [ident]
      rfl
    exact Fin.elim0 (Fin.cast zero slot)

def fixedOrigins : Nat → List (Nat × Nat)
  | 8 => [(3,0)]
  | 9 => [(8,1)]
  | 18 => [(13,1),(14,0),(15,0),(16,0)]
  | _ => []

/-- The unconstrained bits of two dynamic target words overlap other callee
IDs. Their local decoder and Merkle selector give the tighter ranges. -/
def candidateOrigins (id : Nat) : List (Nat × Nat) :=
  fixedOrigins id ++ [(9,9),(9,10),(11,1)]

def leafCallees : Vector Nat 8 := #v[8,9,10,13,14,15,16,18]

def LeafOrigins (program : CheckedProgram) : Type :=
  ∀ i : Fin 8, CallOrigins program (leafCallees[i].toUInt64) (candidateOrigins leafCallees[i])

def checkLeafOrigins (program : CheckedProgram) : Except String (LeafOrigins program) := do
  let checks := fun i : Fin 8 => checkCallOrigins program leafCallees[i].toUInt64 (candidateOrigins leafCallees[i])
  if ok : ∀ i, (checks i).isOk then
    return fun i => (checks i).toOption.get (by
      have passed := ok i
      cases result : checks i <;> simp_all [Except.isOk,Except.toBool,Except.toOption])
  else throw "WOTS leaf caller confinement failed"

end RCSModel.XMSS.Production
end
