module

public import RCSModel.Recursive.ComponentsHeaderRootDigest
public import RCSModel.XMSS.ChainReceipts

/-! The recursive transcript opens with one actual Keccak-f call on four key
words and four header digest words, followed by 17 zero lanes. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production LeanVM.Semantics

def HeaderSeedPorts (r : R1cs) (call : Fin r.sends.size) (key digest : Fin r.receives.size) : Prop :=
  let s := fun i ↦ r.sends[call].getD i (.constant 0)
  let t := fun (slot : Fin r.receives.size) i ↦ r.receives[slot].getD i (.constant 0)
  s 0 = .constant 0 ∧ s 1 = .constant 19 ∧ t digest 0 = .constant headerDigestTag ∧
  t key 0 = .constant 3559081091930473298 ∧ t key 1 = t digest 1 ∧
  (∀ i : Fin 4, s (2+i.val) = t key (2+i.val)) ∧
  (∀ i : Fin 4, s (6+i.val) = t digest (4+i.val)) ∧
  ∀ i : Fin 17, s (10+i.val) = .constant 0

instance (r : R1cs) (call : Fin r.sends.size) (key digest : Fin r.receives.size) :
    Decidable (HeaderSeedPorts r call key digest) := by unfold HeaderSeedPorts; infer_instance

theorem header_seed_ordinal {r : R1cs} {call key digest} (h : HeaderSeedPorts r call key digest)
    (width : 2 ≤ bus) (p : AbstractPermCS.Ports (Message bus) r.sends.size r.receives.size)
    (valid : (r.toConcrete bus).toAbstract.relation p) :
    p.receive key ⟨1,by omega⟩ = p.receive digest ⟨1,by omega⟩ := by
  obtain ⟨_,_,_,_,same,_,_,_⟩ := h
  obtain ⟨frame,_,receipts⟩ := port_bindings r p valid
  apply word_to_F128_injective
  have left := receipts key (⟨1,by omega⟩ : Fin bus)
  have right := receipts digest (⟨1,by omega⟩ : Fin bus)
  exact left.trans ((congrArg (fun x ↦ evalWord x frame) same).trans right.symm)

structure CertifiedHeaderSeed (program : CheckedProgram) where
  source : SourceComponent program 34
  sends : 0 < source.component.sends.size
  receives : 1 < source.component.receives.size
  shape : HeaderSeedPorts source.component ⟨0,sends⟩ ⟨0,by omega⟩ ⟨1,receives⟩
  publicBus : ProgramReceiverPolicy program childPublicTag.toUInt64 [(37,0)]
  digestBus : ProgramReceiverPolicy program headerDigestTag.toUInt64 [(34,1)]

def certifyHeaderSeed (program : CheckedProgram) : Except String (CertifiedHeaderSeed program) := do
  let s ← sourceComponent program 34
  if a : 0 < s.component.sends.size then
    if b : 1 < s.component.receives.size then
      if h : HeaderSeedPorts s.component ⟨0,a⟩ ⟨0,by omega⟩ ⟨1,b⟩ then
        return ⟨s,a,b,h,← checkProgramReceivers program childPublicTag.toUInt64 [(37,0)],
          ← checkProgramReceivers program headerDigestTag.toUInt64 [(34,1)]⟩
  throw "recursive transcript seed ports or call target changed"

def TraceSentAt {source : CheckedProgram} (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (id : Nat) (m : Message source.data.config.bus_words) : Prop :=
  ∃ o : AbstractPermCS.SendOccurrence trace, o.1.val = id ∧ o.message = m

theorem TraceSentAt.sent {source : CheckedProgram} {trace : AbstractPermCS.Trace source.toConcrete.toAbstract}
    {id m} (h : TraceSentAt trace id m) : TraceSent trace m := by
  obtain ⟨o,_,eq⟩ := h
  exact ⟨o.1,o.2.1,o.2.2,eq⟩

/-- The selected receipt of the only permitted receiver belongs to an actual
visit. All other ports of that same visit are available for the next step. -/
theorem receiver_visit_of_send {source : CheckedProgram} {id : Nat} (c : SourceComponent source id)
    (slot : Fin c.component.receives.size) {tag : UInt64}
    (policy : ProgramReceiverPolicy source tag [(id,slot.val)])
    (width : 0 < source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (boundary : statement.publicReceive = 0) {m : Message source.data.config.bus_words}
    (actual : TraceSent trace m) (tagged : m ⟨0,width⟩ = tag) :
    ∃ p : AbstractPermCS.Ports _ c.component.sends.size c.component.receives.size,
      (c.component.toConcrete source.data.config.bus_words).toAbstract.relation p ∧
      p.receive slot = m ∧ (∀ s, TraceSentAt trace id (p.send s)) ∧ ∀ t, TraceReceived trace (p.receive t) := by
  obtain ⟨sender,step,output,same⟩ := actual
  obtain ⟨j,visit,input,equal⟩ := receive_of_send trace valid boundary sender step output
  rw [same] at equal
  have h := policy.allowed width j (trace.ports j visit) (valid.1 j visit) input ((congrFun equal _).trans tagged)
  simp only [List.mem_singleton,Prod.mk.injEq] at h
  have src : source.data.components[j.val]? = some (.r1cs c.component) := by simpa only [h.1] using c.identity
  have ident : source.toConcrete.toAbstract j = (c.component.toConcrete source.data.config.bus_words).toAbstract := by
    unfold Program.toAbstract
    rw [source.component_eq j c.component src]
  let p := AbstractPermCS.Component.castPorts ident (trace.ports j visit)
  have ok := AbstractPermCS.Component.castPorts_relation ident (trace.ports j visit) (valid.1 j visit)
  have sl : Fin.cast (congrArg AbstractPermCS.Component.n_receive ident) input = slot := Fin.ext h.2
  have received := AbstractPermCS.Component.castPorts_receive ident (trace.ports j visit) input
  rw [sl] at received
  refine ⟨p,ok,received.trans equal,?_,?_⟩
  · intro o
    exact ⟨⟨j,visit,Fin.cast (congrArg AbstractPermCS.Component.n_send ident).symm o⟩,h.1,rfl⟩
  · intro t
    exact ⟨j,visit,Fin.cast (congrArg AbstractPermCS.Component.n_receive ident).symm t,rfl⟩

theorem header_seed_lanes {r : R1cs} {call key digest} (shape : HeaderSeedPorts r call key digest)
    (fits : 52 ≤ bus) (p : AbstractPermCS.Ports (Message bus) r.sends.size r.receives.size)
    (valid : (r.toConcrete bus).toAbstract.relation p) (perm : KeccakCall fits (p.send call)) :
    ∃ state : KeccakState,
      (∀ i : Fin 4, state[i.val] = p.receive key ⟨2+i.val,by omega⟩) ∧
      (∀ i : Fin 4, state[4+i.val] = p.receive digest ⟨4+i.val,by omega⟩) ∧
      (∀ i : Fin 17, state[8+i.val] = 0) ∧
      ∀ i : Fin 25, p.send call ⟨27+i.val,by omega⟩ = (keccakF1600 state)[i.val] := by
  obtain ⟨_,_,_,_,_,keyShape,digestShape,pad⟩ := shape
  obtain ⟨state,input,output⟩ := perm.lanes fits _
  refine ⟨state,?_,?_,?_,output⟩
  · intro i
    exact (input ⟨i.val,by omega⟩).symm.trans (sent_received_same r p valid _ _ _ _ (keyShape i))
  · intro i
    have eq := input ⟨4+i.val,by omega⟩
    have v := sent_received_same r p valid call digest ⟨6+i.val,by omega⟩ ⟨4+i.val,by omega⟩ (digestShape i)
    simp only [Fin.val_mk,← Nat.add_assoc] at eq
    exact eq.symm.trans v
  · intro i
    have eq := input ⟨8+i.val,by omega⟩
    have v := sent_constant r p valid call ⟨10+i.val,by omega⟩ 0 (pad i)
    simp only [Fin.val_mk,← Nat.add_assoc] at eq
    exact eq.symm.trans v

end RCSModel.Recursive.Components
