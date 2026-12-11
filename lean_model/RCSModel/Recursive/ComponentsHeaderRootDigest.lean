module

public import RCSModel.Recursive.ComponentsHeaderBlock

/-! The root of the child header (37) initializes the sponge at BEGIN, then
uses the four digest words on the terminal HASH receipt in its HEADER send. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

def headerDigestTag : Nat := 3544458682313163602
def headerBegin : Nat := 2^48

def HeaderRootPorts (r : R1cs) (start announce : Fin r.sends.size)
    (finish publicIn : Fin r.receives.size) : Prop :=
  let s := fun (slot : Fin r.sends.size) i ↦ r.sends[slot].getD i (.constant 0)
  let t := fun (slot : Fin r.receives.size) i ↦ r.receives[slot].getD i (.constant 0)
  s start 0 = .constant headerHashTag ∧ s start 1 = t publicIn 1 ∧
  s start 2 = .constant 0 ∧ s start 3 = .constant headerBegin ∧
  (∀ i : Fin 25, s start (4+i.val) = .constant 0) ∧
  t finish 0 = .constant headerHashTag ∧ t finish 2 = .constant 1 ∧
  (∀ i : Fin 21, t finish (8+i.val) = .constant 0) ∧
  s announce 0 = .constant headerDigestTag ∧ s announce 1 = t publicIn 1 ∧
  s announce 1 = t finish 1 ∧ ∀ i : Fin 4, s announce (4+i.val) = t finish (4+i.val)

instance (r : R1cs) (start announce : Fin r.sends.size) (finish publicIn : Fin r.receives.size) :
    Decidable (HeaderRootPorts r start announce finish publicIn) := by
  unfold HeaderRootPorts
  infer_instance

structure CertifiedHeaderRoot (program : CheckedProgram) where
  source : SourceComponent program 37
  sends : 448 < source.component.sends.size
  receives : 2 < source.component.receives.size
  shape : HeaderRootPorts source.component ⟨448,sends⟩ ⟨349,by omega⟩ ⟨2,receives⟩ ⟨0,by omega⟩

def certifyHeaderRoot (program : CheckedProgram) : Except String (CertifiedHeaderRoot program) := do
  let source ← sourceComponent program 37
  if sends : 448 < source.component.sends.size then
    if receives : 2 < source.component.receives.size then
      if shape : HeaderRootPorts source.component ⟨448,sends⟩ ⟨349,by omega⟩ ⟨2,receives⟩ ⟨0,by omega⟩
      then return ⟨source,sends,receives,shape⟩
  throw "recursive header root HASH initialization or receipt changed"

theorem header_root_initial {r : R1cs} {start announce finish publicIn}
    (shape : HeaderRootPorts r start announce finish publicIn) (width : 29 ≤ bus)
    (p : AbstractPermCS.Ports (Message bus) r.sends.size r.receives.size)
    (valid : (r.toConcrete bus).toAbstract.relation p) :
    p.send start ⟨0,by omega⟩ = headerHashTag.toUInt64 ∧
    p.send start ⟨1,by omega⟩ = p.receive publicIn ⟨1,by omega⟩ ∧
    p.send start ⟨2,by omega⟩ = 0 ∧ p.send start ⟨3,by omega⟩ = headerBegin.toUInt64 ∧
    ∀ i : Fin 25, p.send start ⟨4+i.val,by omega⟩ = 0 := by
  obtain ⟨tag,child,flag,cursor,state,_⟩ := shape
  exact ⟨sent_constant r p valid _ _ _ tag,sent_received_same r p valid _ _ _ _ child,
    sent_constant r p valid _ _ 0 flag,sent_constant r p valid _ _ _ cursor,
    fun i ↦ sent_constant r p valid _ _ 0 (state i)⟩

theorem header_root_final {r : R1cs} {start announce finish publicIn}
    (shape : HeaderRootPorts r start announce finish publicIn) (width : 29 ≤ bus)
    (p : AbstractPermCS.Ports (Message bus) r.sends.size r.receives.size)
    (valid : (r.toConcrete bus).toAbstract.relation p) :
    p.receive finish ⟨0,by omega⟩ = headerHashTag.toUInt64 ∧ p.receive finish ⟨2,by omega⟩ = 1 ∧
    (∀ i : Fin 21, p.receive finish ⟨8+i.val,by omega⟩ = 0) ∧
    p.send announce ⟨0,by omega⟩ = headerDigestTag.toUInt64 ∧
    p.send announce ⟨1,by omega⟩ = p.receive publicIn ⟨1,by omega⟩ ∧
    p.send announce ⟨1,by omega⟩ = p.receive finish ⟨1,by omega⟩ ∧
    ∀ i : Fin 4, p.send announce ⟨4+i.val,by omega⟩ = p.receive finish ⟨4+i.val,by omega⟩ := by
  obtain ⟨_,_,_,_,_,tag,flag,unused,kind,child,who,digest⟩ := shape
  exact ⟨received_constant r p valid _ _ _ tag,received_constant r p valid _ _ 1 flag,
    fun i ↦ received_constant r p valid _ _ 0 (unused i),sent_constant r p valid _ _ _ kind,
    sent_received_same r p valid _ _ _ _ child,sent_received_same r p valid _ _ _ _ who,
    fun i ↦ sent_received_same r p valid _ _ _ _ (digest i)⟩

end RCSModel.Recursive.Components
