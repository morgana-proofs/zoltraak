module

public import RCSModel.Recursive.ComponentsFoldRecord

/-! For a real call to component 24 the same returned record supplies the
chained digest, claimed scalar and functional coefficient. Both Keccak calls
are matched exceptional-component visits in the original trace. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

def MatchedRecord (width : 130 ≤ bus) (m record : Message bus) : Prop :=
  record ⟨0,by omega⟩=0 ∧ record ⟨1,by omega⟩=m ⟨4,by omega⟩ ∧
  record ⟨2,by omega⟩=m ⟨2,by omega⟩ ∧ record ⟨3,by omega⟩=m ⟨3,by omega⟩ ∧
  ∀ i : Fin 86, record ⟨4+i.val,by omega⟩=m ⟨6+i.val,by omega⟩

def RecordUpdate (width : 130 ≤ bus) (m record : Message bus) : Prop :=
  messageDigest m 120 (by omega) = Id.run (Accumulator.hashWordsWith (m := Id) keccakF1600
    ([Accumulator.foldLink] ++ (messageDigest m 101 (by omega)).toList ++ (messageDigest record 90 (by omega)).toList)) ∧
  ∀ old : KeccakState, (∀ j : Fin 9, old[16+j.val]=m ⟨92+j.val,by omega⟩) →
    let next := keccakF1600 (duplexInput ⟨old,[],none⟩)
    let random := challengeOf next
    let weighted := random * messageField record 96 (by omega)
    let tensor := word_to_F128 (m ⟨5,by omega⟩)
    (∀ j : Fin 9, next[16+j.val]=m ⟨111+j.val,by omega⟩) ∧
    messageField m 124 (by omega)=messageField m 105 (by omega)+random*messageField record 94 (by omega) ∧
    messageField m 126 (by omega)=messageField m 107 (by omega)+weighted*tensor ∧
    messageField m 128 (by omega)=messageField m 109 (by omega)+weighted*(1+tensor)

theorem fold_record_executes {source} (c : CertifiedFoldRecord source)
    (sponges : CertifiedSponges source) (callees : ChainCallees source) (width : 130 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace) (closed : statement.publicReceive=0)
    (m : Message source.data.config.bus_words) (actual : TraceSent trace m)
    (tag : m ⟨0,by omega⟩=0) (key : m ⟨1,by omega⟩=24) :
    ∃ record, TraceSent trace record ∧ MatchedRecord width m record ∧ RecordUpdate width m record := by
  let src := c.weights.step
  let r := src.component
  have identity (i : Fin source.toConcrete.n_components) (id : i.val=24) :
      source.toConcrete.toAbstract i = (r.toConcrete source.data.config.bus_words).toAbstract := by
    have h : source.data.components[i.val]? = some (.r1cs r) := by simpa only [id] using src.identity
    unfold Program.toAbstract
    rw [source.component_eq i r h]
  have live : 0 < (r.toConcrete source.data.config.bus_words).toAbstract.n_receive := c.weights.receives
  obtain ⟨p,ok,input,sent⟩ := called_of_send trace valid closed (by omega) 24 _ live c.callee identity m actual tag key
  let who : Fin r.receives.size := ⟨0,c.weights.receives⟩
  let recSlot : Fin r.sends.size := ⟨0,by have : 3 ≤ r.sends.size := c.weights.sends; omega⟩
  let perm : Fin r.sends.size := ⟨1,by have : 3 ≤ r.sends.size := c.weights.sends; omega⟩
  let hash : Fin r.sends.size := ⟨2,c.weights.sends⟩
  change p.receive who = m at input
  subst m
  obtain ⟨zero,target,index,serial,point,permTag,permId,_,_,hashTag,hashId,_⟩ := c.shape
  have keccak (slot : Fin r.sends.size) (h0 : r.sends[slot].getD 0 (.constant 0) = .constant 0)
      (h1 : r.sends[slot].getD 1 (.constant 0) = .constant 19) : KeccakCall (by omega) (p.send slot) :=
    keccakCall_of_send sponges callees trace valid closed (by omega) _ (sent slot)
      (sent_constant r p ok slot _ 0 h0) (sent_constant r p ok slot _ 19 h1)
  refine ⟨p.send recSlot,sent recSlot,?_,fold_record_digest c.shape width p ok (keccak hash hashTag hashId),?_⟩
  · exact ⟨sent_constant r p ok _ _ 0 zero,sent_received_same r p ok _ _ _ _ target,
      sent_received_same r p ok _ _ _ _ index,sent_received_same r p ok _ _ _ _ serial,
      fun j ↦ sent_received_same r p ok _ _ _ _ (point j)⟩
  · intro old prior
    obtain ⟨random,cap⟩ := fold_record_challenge c.shape width p ok (keccak perm permTag permId) old prior
    have weights := fold_weight_ports c.weights width p ok
    dsimp only at weights ⊢
    rw [random] at weights
    exact ⟨cap,weights⟩

end RCSModel.Recursive.Components
