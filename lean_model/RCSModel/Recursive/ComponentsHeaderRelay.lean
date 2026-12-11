module

public import RCSModel.Recursive.ComponentsHeaderDigest
public import RCSModel.Recursive.TraceRelay

/-! The tagged HASH channel has exactly one entry and one exit on each
header sponge visit. The other 17 receipts supply WORDs; its other output
is a permutation request. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

theorem block_hash_io (p : AbstractPermCS.Ports (Message bus) 2 18) (width : 1 ≤ bus)
    (valid : (headerBlock.toConcrete bus).toAbstract.relation p) :
    (∀ k : Fin 18, p.receive k ⟨0,by omega⟩ = headerHashTag.toUInt64 ↔ k = 0) ∧
    ∀ k : Fin 2, p.send k ⟨0,by omega⟩ = headerHashTag.toUInt64 ↔ k = 1 := by
  constructor
  · intro k
    by_cases h : k = 0
    · subst k
      exact iff_of_true (received_constant headerBlock p valid (0 : Fin 18) _ _ (by
        simp [headerBlock,Array.getD_eq_getD_getElem?,Array.getElem?_append])) rfl
    · let j : Fin 17 := ⟨k.val-1,by omega⟩
      have different : k.val ≠ 0 := fun z ↦ h (Fin.ext z)
      have position : k = blockWordSlot j := Fin.ext (by dsimp [blockWordSlot,j]; omega)
      have tag := received_constant headerBlock p valid (blockWordSlot j) (⟨0,by omega⟩ : Fin bus)
        headerWordTag (by
          simp (disch := omega) [headerBlock,headerBlockWord,blockWordSlot,Array.getD,
            Array.getElem_append,Array.getElem_ofFn,show ¬1+j.val<1 by omega])
      rw [← position] at tag
      rw [tag]
      exact iff_of_false (by decide) h
  · intro k
    fin_cases k
    · have tag := sent_constant headerBlock p valid (0 : Fin 2) (⟨0,by omega⟩ : Fin bus) 0
        (by simp [headerBlock,Array.getD_eq_getD_getElem?,Array.getElem?_append])
      change p.send (0 : Fin 2) ⟨0,by omega⟩ = headerHashTag.toUInt64 ↔ (0 : Fin 2) = 1
      exact iff_of_false (fun h ↦ (by decide : (0 : Nat).toUInt64 ≠ headerHashTag.toUInt64) (tag.symm.trans h))
        (by decide)
    · exact iff_of_true (sent_constant headerBlock p valid (1 : Fin 2) _ _ (by
        simp [headerBlock,Array.getD_eq_getD_getElem?,Array.getElem?_append])) rfl

def CertifiedHeaderBlock.index {source} (c : CertifiedHeaderBlock source) : Fin source.toConcrete.n_components :=
  ⟨43,(Array.getElem_of_getElem? c.descriptor).1⟩

theorem CertifiedHeaderBlock.component {source} (c : CertifiedHeaderBlock source) :
    source.toConcrete.toAbstract c.index = (headerBlock.toConcrete source.data.config.bus_words).toAbstract := by
  unfold Program.toAbstract
  rw [source.component_eq c.index headerBlock c.descriptor]

def CertifiedHeaderBlock.inputPort {source} (c : CertifiedHeaderBlock source) :
    Fin (source.toConcrete.toAbstract c.index).n_receive :=
  Fin.cast (congrArg AbstractPermCS.Component.n_receive c.component).symm (0 : Fin 18)

def CertifiedHeaderBlock.outputPort {source} (c : CertifiedHeaderBlock source) :
    Fin (source.toConcrete.toAbstract c.index).n_send :=
  Fin.cast (congrArg AbstractPermCS.Component.n_send c.component).symm (1 : Fin 2)

theorem CertifiedHeaderBlock.actual_io {source} (c : CertifiedHeaderBlock source)
    (width : 1 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (v : Fin (trace.n_cmp_inst c.index)) :
    (∀ i, (trace.ports c.index v).receive i ⟨0,by omega⟩ = headerHashTag.toUInt64 ↔ i = c.inputPort) ∧
    ∀ o, (trace.ports c.index v).send o ⟨0,by omega⟩ = headerHashTag.toUInt64 ↔ o = c.outputPort := by
  let p := AbstractPermCS.Component.castPorts c.component (trace.ports c.index v)
  have hp := AbstractPermCS.Component.castPorts_relation c.component _ (valid.1 c.index v)
  obtain ⟨inc,out⟩ := block_hash_io p width hp
  constructor
  · intro i
    let k : Fin 18 := Fin.cast (congrArg AbstractPermCS.Component.n_receive c.component) i
    have eq : p.receive k = (trace.ports c.index v).receive i :=
      AbstractPermCS.Component.castPorts_receive c.component (trace.ports c.index v) i
    constructor
    · intro h
      exact Fin.ext (congrArg (fun z : Fin 18 ↦ z.val) ((inc k).mp ((congrFun eq _).trans h)))
    · intro h
      have hv := congrArg Fin.val h
      exact (congrFun eq _).symm.trans ((inc k).mpr (Fin.ext hv))
  · intro o
    let k : Fin 2 := Fin.cast (congrArg AbstractPermCS.Component.n_send c.component) o
    have eq : p.send k = (trace.ports c.index v).send o :=
      AbstractPermCS.Component.castPorts_send c.component (trace.ports c.index v) o
    constructor
    · intro h
      exact Fin.ext (congrArg (fun z : Fin 2 ↦ z.val) ((out k).mp ((congrFun eq _).trans h)))
    · intro h
      have hv := congrArg Fin.val h
      exact (congrFun eq _).symm.trans ((out k).mpr (Fin.ext hv))

/-- Every HASH sent outside the relay reaches the deployed terminal port of
some header root, following a finite sequence of actual header-block visits. -/
theorem header_hash_reaches_root {source} (c : CertifiedHeaderBlock source)
    (width : 1 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace) (closed : statement.publicReceive=0)
    (id : Fin source.toConcrete.n_components) (outside : id.val ≠ 43) (v : Fin (trace.n_cmp_inst id))
    (out : Fin (source.toConcrete.toAbstract id).n_send)
    (tag : (trace.ports id v).send out ⟨0,by omega⟩ = headerHashTag.toUInt64) :
    ∃ (root : Fin source.toConcrete.n_components) (last : Fin (trace.n_cmp_inst root))
      (slot : Fin (source.toConcrete.toAbstract root).n_receive),
      root.val = 37 ∧ slot.val = 2 ∧ Relation.ReflTransGen (fun a b ↦
        ∃ j, (trace.ports c.index j).receive c.inputPort = a ∧ (trace.ports c.index j).send c.outputPort = b)
        ((trace.ports id v).send out) ((trace.ports root last).receive slot) := by
  obtain ⟨root,last,slot,external,tagged,path⟩ := trace_relay_terminal trace valid closed
    (fun m ↦ m ⟨0,by omega⟩ = headerHashTag.toUInt64) c.index c.inputPort c.outputPort
    (fun j ↦ (c.actual_io width trace valid j).1) (fun j ↦ (c.actual_io width trace valid j).2)
    id (fun h ↦ outside (congrArg Fin.val h)) v out tag
  have h := c.hashReceivers.allowed width root (trace.ports root last) (valid.1 root last) slot tagged
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h | h
  · exact ⟨root,last,slot,h.1,h.2,path⟩
  · exact False.elim (external (Fin.ext h.1))

end RCSModel.Recursive.Components
