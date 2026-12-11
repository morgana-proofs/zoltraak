module

public import RCSModel.Recursive.ComponentsFoldOutput
public import RCSModel.Recursive.WordSums

/-! Component 24 updates the random linear combination and both terminal
matrix weights. Its native products and Boolean-word outputs share a mixed
frame. The tag supplied by the child selects the matrix for this record. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production LeanVM.Parameters

def FoldWeightRows (r : R1cs) : Prop :=
  r.bitWords = 2 ∧ r.native[0]? = some #[contiguousPair 244,contiguousPair 240,contiguousPair 294] ∧
  r.native[1]? = some #[contiguousPair 244,contiguousPair 242,contiguousPair 296] ∧
  r.native[2]? = some #[contiguousPair 296,wordForm 130,contiguousPair 298]

instance (r : R1cs) : Decidable (FoldWeightRows r) := by unfold FoldWeightRows; infer_instance

private theorem logicalWord {n} (w : Fin n → UInt64) (col : Nat) (inside : 128 ≤ col) :
    readNative 2 w col = readNative 0 w (col-126) := by
  simp only [readNative,show ¬col<64*2 by omega,ite_false,Nat.mul_zero,Nat.not_lt_zero,Nat.zero_add,Nat.sub_zero,
    show 2+col-64*2=col-126 by omega]

/-- Three products on the actual mixed frame. Pair indices in the result
are physical word positions, including the two initially bit-addressed words. -/
theorem fold_weight_products {r : R1cs} (rows : FoldWeightRows r)
    (frame : Frame (64*r.witnessWords)) (ok : (r.toConcrete bus).field.Holds frame.toField) :
    let w := readNative 0 (wordsOfFrame frame)
    let p := fieldPair w
    p 168 = p 118 * p 114 ∧ p 170 = p 118 * p 116 ∧ p 172 = p 170 * w 4 := by
  obtain ⟨pref,a,b,c⟩ := rows
  let w := wordsOfFrame frame
  let v := nativeFormValue 2 w
  have rule {i : Nat} {f g h : NativeForm} (identity : r.native[i]? = some #[f,g,h]) : v f * v g = v h := by
    have bound := (Array.getElem_of_getElem? identity).1
    have eq := native_row_equation r ⟨i,bound⟩ _ _ _
      (Option.some.inj ((Array.getElem?_eq_getElem bound).symm.trans identity)) frame ok
    simpa only [pref,v,w] using eq
  have pair (col : Nat) (hc : 128 ≤ col) : v (contiguousPair col) = fieldPair (readNative 0 w) (col-126) := by
    change nativeFormValue 2 w (contiguousPair col) = _
    rw [contiguousPair,pairForm_eval 2 _ _ w,logicalWord w col hc,logicalWord w (col+1) (by omega)]
    change _ = _ + _ * readNative 0 w (col-126+1)
    rw [show col+1-126=col-126+1 by omega]
  have flag : v (wordForm 130) = readNative 0 w 4 := (wordForm_eval 2 _ w).trans (logicalWord w 130 (by decide))
  have x := rule a
  have y' := rule b
  have z := rule c
  rw [pair 244 (by decide),pair 240 (by decide),pair 294 (by decide)] at x
  rw [pair 244 (by decide),pair 242 (by decide),pair 296 (by decide)] at y'
  rw [pair 296 (by decide),flag,pair 298 (by decide)] at z
  exact ⟨x.symm,y'.symm,z.symm⟩

def FoldWeightPorts (r : R1cs) (s : 3 ≤ r.sends.size) (t : 1 ≤ r.receives.size) : Prop :=
  let recv := r.receives[0]
  FoldPortPair r.sends[0] 94 114 ∧ FoldPortPair r.sends[0] 96 116 ∧ FoldPortPair r.sends[1] 27 118 ∧
    FoldPortPair recv 105 104 ∧ FoldPortPair recv 107 106 ∧ FoldPortPair recv 109 108 ∧
    recv.getD 5 (.constant 0) = .witness 4 ∧
    ∀ j : Fin 2, recv.getD (124+j.val) (.constant 0) = xorFrameWords [104+j.val,168+j.val] ∧
      recv.getD (126+j.val) (.constant 0) = xorFrameWords [106+j.val,172+j.val] ∧
      recv.getD (128+j.val) (.constant 0) = xorFrameWords [108+j.val,170+j.val,172+j.val]

instance (r : R1cs) (s : 3 ≤ r.sends.size) (t : 1 ≤ r.receives.size) : Decidable (FoldWeightPorts r s t) := by
  unfold FoldWeightPorts
  infer_instance

structure CertifiedFoldWeights (source : CheckedProgram) where
  step : SourceComponent source 24
  nwords : 174 ≤ step.component.witnessWords
  sends : 3 ≤ step.component.sends.size
  receives : 1 ≤ step.component.receives.size
  rows : FoldWeightRows step.component
  ports : FoldWeightPorts step.component sends receives

def certifyFoldWeights (source : CheckedProgram) : Except String (CertifiedFoldWeights source) := do
  let step ← sourceComponent source 24
  if n : 174 ≤ step.component.witnessWords then
    if s : 3 ≤ step.component.sends.size then
      if t : 1 ≤ step.component.receives.size then
        if rows : FoldWeightRows step.component then
          if ports : FoldWeightPorts step.component s t then return ⟨step,n,s,t,rows,ports⟩
  throw "recursive claim-record multiplication rows or terminal weight ports changed"

/-- Current claim and both matrix weights after one record, in terms of the
record's returned value, its returned functional, and the fresh challenge.
The matrix-choice word is 1 on the first two child records and 0 thereafter. -/
theorem fold_weight_ports {source} (c : CertifiedFoldWeights source) (width : 130 ≤ bus)
    (p : AbstractPermCS.Ports (Message bus) c.step.component.sends.size c.step.component.receives.size)
    (ok : (c.step.component.toConcrete bus).toAbstract.relation p) :
    let m := p.receive ⟨0,by have := c.receives; omega⟩
    let record := p.send ⟨0,by have := c.sends; omega⟩
    let u := messageField (p.send ⟨1,by have := c.sends; omega⟩) 27 (by omega)
    let functional := u * messageField record 96 (by omega)
    let choose := word_to_F128 (m ⟨5,by omega⟩)
    messageField m 124 (by omega) = messageField m 105 (by omega) + u * messageField record 94 (by omega) ∧
    messageField m 126 (by omega) = messageField m 107 (by omega) + functional*choose ∧
    messageField m 128 (by omega) = messageField m 109 (by omega) + functional*(1+choose) := by
  have n := c.nwords
  let input : Fin c.step.component.receives.size := ⟨0,by have := c.receives; omega⟩
  let recSlot : Fin c.step.component.sends.size := ⟨0,by have := c.sends; omega⟩
  let perm : Fin c.step.component.sends.size := ⟨1,by have := c.sends; omega⟩
  obtain ⟨frame,_,holds,sent,received⟩ := frame_port_bindings c.step.component p ok
  obtain ⟨val,weight,random,oldTarget,oldTensor,oldKeccak,flag,xorRows⟩ := c.ports
  let w := readNative 0 (wordsOfFrame frame)
  let m := p.receive input
  have rand := random.value (by omega) frame (p.send perm) (sent perm)
  have v := val.value (by omega) frame (p.send recSlot) (sent recSlot)
  have f := weight.value (by omega) frame (p.send recSlot) (sent recSlot)
  have a := oldTarget.value (by omega) frame m (received input)
  have b := oldTensor.value (by omega) frame m (received input)
  have d := oldKeccak.value (by omega) frame m (received input)
  have choice : word_to_F128 (m ⟨5,by omega⟩) = w 4 := by
    have h := received input (⟨5,by omega⟩ : Fin bus)
    simp only [input,Fin.val_mk,flag,witnessWord_nativeRead] at h
    exact h.symm
  have target : messageField m 124 (by omega) = fieldPair w 104 + fieldPair w 168 := by
    have h := xor_port_pair frame m _ 124 (by omega) [⟨104,by omega⟩,⟨168,by omega⟩] (received input)
      (fun j ↦ (xorRows j).1)
    simpa only [messageField,fieldPair,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using h
  have tensor : messageField m 126 (by omega) = fieldPair w 106 + fieldPair w 172 := by
    have h := xor_port_pair frame m _ 126 (by omega) [⟨106,by omega⟩,⟨172,by omega⟩] (received input)
      (fun j ↦ (xorRows j).2.1)
    simpa only [messageField,fieldPair,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using h
  have keccak : messageField m 128 (by omega) = fieldPair w 108 + (fieldPair w 170 + fieldPair w 172) := by
    have h := xor_port_pair frame m _ 128 (by omega) [⟨108,by omega⟩,⟨170,by omega⟩,⟨172,by omega⟩]
      (received input) (fun j ↦ (xorRows j).2.2)
    simpa only [messageField,fieldPair,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using h
  obtain ⟨valueProd,weightProd,selected⟩ := fold_weight_products c.rows frame holds
  change fieldPair w 168 = _ at valueProd
  change fieldPair w 170 = _ at weightProd
  change fieldPair w 172 = _ at selected
  dsimp only
  rw [target,tensor,keccak,a,b,d,v,f,rand,choice,valueProd,selected,weightProd]
  exact ⟨rfl,rfl,by ring⟩

end RCSModel.Recursive.Components
