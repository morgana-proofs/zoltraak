module

public import RCSModel.Recursive.ComponentsArithmetic
public import RCSModel.Recursive.ComponentsFoldSeed

/-! Each input child contributes 15 successive record transitions, all
using the same evaluation point and child index. The child cursor advances
by ordinary integer addition with a checked 32-bit carry. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

def FoldChildPorts (r : R1cs) (s : 16 ≤ r.sends.size) (t : 1 ≤ r.receives.size) : Prop :=
  let inCursor := fun i ↦ r.receives[0].getD i (.constant 0)
  let outCursor := fun i ↦ r.sends[15].getD i (.constant 0)
  let call := fun (k : Fin 15) i ↦ r.sends[k.val].getD i (.constant 0)
  inCursor 0 = .constant 7161968533139833682 ∧ outCursor 0 = .constant 7161968533139833682 ∧
    inCursor 1 = bitRange 0 32 ∧ outCursor 1 = bitRange 6784 32 ∧
    (∀ k : Fin 15, call k 0 = .constant 0 ∧ call k 1 = .constant 24 ∧ call k 2 = inCursor 1 ∧
      call k 3 = .constant k.val ∧ call k 4 = .constant (25+min k.val 3) ∧
      call k 5 = .constant (if k.val<2 then 1 else 0)) ∧
    (∀ (k : Fin 15) (j : Fin 86), call k (6+j.val) = inCursor (2+j.val)) ∧
    (∀ j : Fin 86, outCursor (2+j.val) = inCursor (2+j.val)) ∧
    (∀ j : Fin 19, call 0 (92+j.val) = inCursor (88+j.val) ∧ outCursor (88+j.val) = call 14 (111+j.val)) ∧
    ∀ (k : Fin 14) (j : Fin 19), call k.succ (92+j.val) = call k.castSucc (111+j.val)

instance (r : R1cs) (s : 16 ≤ r.sends.size) (t : 1 ≤ r.receives.size) : Decidable (FoldChildPorts r s t) := by
  unfold FoldChildPorts
  infer_instance

structure CertifiedFoldChild (source : CheckedProgram) where
  child : SourceComponent source 23
  sends : child.component.sends.size=16
  receives : child.component.receives.size=1
  words : 6816 ≤ 64*child.component.witnessWords
  add : AddSlice child.component 32 (wordBitForm 0 32) (constantBitForm 1) (wordBitForm 6784 32)
  shape : FoldChildPorts child.component sends.ge receives.ge
  cursor : ProgramReceiverPolicy source 7161968533139833682 [(22,1),(23,0)]
  producers : ProgramSenderPolicy source 7161968533139833682 [(22,2),(23,15)]

def certifyFoldChild (source : CheckedProgram) : Except String (CertifiedFoldChild source) := do
  let c ← sourceComponent source 23
  if s : c.component.sends.size = 16 then
    if t : c.component.receives.size = 1 then
      if w : 6816 ≤ 64*c.component.witnessWords then
        if h : FoldChildPorts c.component s.ge t.ge then
          return ⟨c,s,t,w,← checkAddSlice c.component 64 32 (wordBitForm 0 32) (constantBitForm 1) (wordBitForm 6784 32),
            h,← checkProgramReceivers source 7161968533139833682 [(22,1),(23,0)],
            ← checkProgramSenders source 7161968533139833682 [(22,2),(23,15)]⟩
  throw "recursive child fold cursor, record sequence or increment changed"

theorem fold_child_increments {source} (c : CertifiedFoldChild source) (fits : 2 ≤ bus)
    (p : AbstractPermCS.Ports (Message bus) c.child.component.sends.size c.child.component.receives.size)
    (ok : (c.child.component.toConcrete bus).toAbstract.relation p) :
    (p.send ⟨15,by rw [c.sends]; decide⟩ ⟨1,by omega⟩).toNat =
      (p.receive ⟨0,by rw [c.receives]; decide⟩ ⟨1,by omega⟩).toNat+1 := by
  obtain ⟨_,_,old,new',_⟩ := c.shape
  obtain ⟨frame,holds,_,sent,received⟩ := frame_port_bindings c.child.component p ok
  let src : Fin c.child.component.receives.size := ⟨0,by rw [c.receives]; decide⟩
  let dst : Fin c.child.component.sends.size := ⟨15,by rw [c.sends]; decide⟩
  have inc := slice_add_constant (bus := bus) frame holds 0 1 6784 (by have := c.words; omega)
    (by have := c.words; omega) (by decide) c.add
  have a := received src (⟨1,by omega⟩ : Fin bus)
  have b := sent dst (⟨1,by omega⟩ : Fin bus)
  dsimp only at old new'
  dsimp only [src,dst,Fin.val_mk] at a b
  rw [old,bitRange_sliceWord frame 0 32 (by decide) (by have := c.words; omega)] at a
  rw [new',bitRange_sliceWord frame 6784 32 (by decide) (by have := c.words; omega)] at b
  rw [← word_to_F128_injective a,← word_to_F128_injective b]
  exact inc.symm

/-- All 15 record visits receive the same child ordinal and public point.
The 19-word fold state passes from record to record, then into the cursor of
the next child. The first two records contribute to the tensor weight. -/
theorem fold_child_records {source} (c : CertifiedFoldChild source) (width : 130 ≤ bus)
    (p : AbstractPermCS.Ports (Message bus) c.child.component.sends.size c.child.component.receives.size)
    (ok : (c.child.component.toConcrete bus).toAbstract.relation p) :
    let call := fun i : Fin 15 ↦ p.send ⟨i.val,by rw [c.sends]; omega⟩
    let src := p.receive ⟨0,by rw [c.receives]; decide⟩
    let dst := p.send ⟨15,by rw [c.sends]; decide⟩
    (∀ i : Fin 15, call i ⟨0,by omega⟩ = 0 ∧ call i ⟨1,by omega⟩ = 24 ∧
      call i ⟨2,by omega⟩ = src ⟨1,by omega⟩ ∧ call i ⟨3,by omega⟩ = i.val.toUInt64 ∧
      call i ⟨4,by omega⟩ = (25 + min i.val 3).toUInt64 ∧
      call i ⟨5,by omega⟩ = (if i.val<2 then 1 else 0 : Nat).toUInt64) ∧
    (∀ (i : Fin 15) (j : Fin 86), call i ⟨6+j.val,by omega⟩ = src ⟨2+j.val,by omega⟩) ∧
    (∀ j : Fin 86, dst ⟨2+j.val,by omega⟩ = src ⟨2+j.val,by omega⟩) ∧
    (∀ j : Fin 19, call 0 ⟨92+j.val,by omega⟩ = src ⟨88+j.val,by omega⟩ ∧
      dst ⟨88+j.val,by omega⟩ = call 14 ⟨111+j.val,by omega⟩) ∧
    ∀ (i : Fin 14) (j : Fin 19), call i.succ ⟨92+j.val,by omega⟩ = call i.castSucc ⟨111+j.val,by omega⟩ := by
  obtain ⟨_,_,_,_,kinds,point,pointOut,ends,link⟩ := c.shape
  let r := c.child.component
  refine ⟨?_,fun i j ↦ sent_received_same r p ok _ _ _ _ (point i j),
    fun j ↦ sent_received_same r p ok _ _ _ _ (pointOut j),
    fun j ↦ ⟨sent_received_same r p ok _ _ _ _ (ends j).1,sent_sent_same r p ok _ _ _ _ (ends j).2⟩,
    fun i j ↦ sent_sent_same r p ok _ _ _ _ (link i j)⟩
  intro i
  obtain ⟨tag,id,index,record,target,tensor⟩ := kinds i
  exact ⟨sent_constant r p ok _ _ 0 tag,sent_constant r p ok _ _ 24 id,sent_received_same r p ok _ _ _ _ index,
    sent_constant r p ok _ _ _ record,sent_constant r p ok _ _ _ target,sent_constant r p ok _ _ _ tensor⟩

end RCSModel.Recursive.Components
