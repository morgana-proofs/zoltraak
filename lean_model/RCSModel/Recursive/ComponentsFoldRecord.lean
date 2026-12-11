module

public import RCSModel.Recursive.ComponentsFoldWeights
public import RCSModel.Recursive.ComponentsFoldSeed

/-! A fold record has its own matrix-prover receipt, a fresh sponge squeeze
and one domain-separated hash linking its digest to the previous digest. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

def FoldRecordPorts (r : R1cs) (s : 3 ≤ r.sends.size) (t : 1 ≤ r.receives.size) : Prop :=
  let record := fun i ↦ r.sends[0].getD i (.constant 0)
  let perm := fun i ↦ r.sends[1].getD i (.constant 0)
  let hash := fun i ↦ r.sends[2].getD i (.constant 0)
  let caller := fun i ↦ r.receives[0].getD i (.constant 0)
  record 0 = .constant 0 ∧ record 1 = caller 4 ∧ record 2 = caller 2 ∧ record 3 = caller 3 ∧
    (∀ i : Fin 86, record (4+i.val) = caller (6+i.val)) ∧
    perm 0 = .constant 0 ∧ perm 1 = .constant 19 ∧ (∀ i : Fin 16, perm (2+i.val) = .constant 0) ∧
    (∀ i : Fin 9, perm (18+i.val) = caller (92+i.val) ∧ perm (43+i.val) = caller (111+i.val)) ∧
    hash 0 = .constant 0 ∧ hash 1 = .constant 19 ∧ hash 2 = .constant Accumulator.foldLink.toNat ∧
    (∀ i : Fin 4, hash (3+i.val) = caller (101+i.val) ∧ hash (7+i.val) = record (90+i.val) ∧
      hash (27+i.val) = caller (120+i.val)) ∧
    ∀ i : Fin 16, hash (11+i.val) = .constant ((shortTrailer 9).getD i.val 0).toNat

instance (r : R1cs) (s : 3 ≤ r.sends.size) (t : 1 ≤ r.receives.size) : Decidable (FoldRecordPorts r s t) := by
  unfold FoldRecordPorts
  infer_instance

structure CertifiedFoldRecord (source : CheckedProgram) where
  weights : CertifiedFoldWeights source
  shape : FoldRecordPorts weights.step.component weights.sends weights.receives
  callee : ProgramCallPolicy source 24 [(24,0)]

def certifyFoldRecord (source : CheckedProgram) : Except String (CertifiedFoldRecord source) := do
  let weights ← certifyFoldWeights source
  if shape : FoldRecordPorts weights.step.component weights.sends weights.receives then
    return ⟨weights,shape,← checkProgramCalls source 24 [(24,0)]⟩
  throw "fold record call, capacity or chained digest ports changed"

def messageDigest (m : Message bus) (off : Nat) (fits : off+3 < bus) : Digest256 :=
  Vector.ofFn (fun i : Fin 4 ↦ m ⟨off+i.val,by omega⟩)

theorem fold_record_digest {r : R1cs} {s t} (shape : FoldRecordPorts r s t) (width : 130 ≤ bus)
    (p : AbstractPermCS.Ports (Message bus) r.sends.size r.receives.size) (ok : (r.toConcrete bus).toAbstract.relation p)
    (child : KeccakCall (by omega) (p.send ⟨2,by omega⟩)) :
    let m := p.receive ⟨0,by omega⟩
    let record := p.send ⟨0,by omega⟩
    messageDigest m 120 (by omega) = Id.run (Accumulator.hashWordsWith (m := Id) keccakF1600
      ([Accumulator.foldLink] ++ (messageDigest m 101 (by omega)).toList ++ (messageDigest record 90 (by omega)).toList)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,domain,lanes,pad⟩ := shape
  let who : Fin r.receives.size := ⟨0,by omega⟩
  let recSlot : Fin r.sends.size := ⟨0,by omega⟩
  let hash : Fin r.sends.size := ⟨2,by omega⟩
  let ws := [Accumulator.foldLink] ++ (messageDigest (p.receive who) 101 (by omega)).toList ++
    (messageDigest (p.send recSlot) 90 (by omega)).toList
  have len : ws.length=9 := by simp [ws]
  have data (i : Fin 25) : p.send hash ⟨2+i.val,by omega⟩ = (ws++shortTrailer ws.length).getD i.val 0 := by
    rw [len]
    by_cases body : i.val<9
    · have split : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 := by omega
      rcases split with h|h|h|h|h|h|h|h|h <;> simp only [h]
      · exact sent_constant r p ok hash _ Accumulator.foldLink.toNat domain
      · exact sent_received_same r p ok hash who _ _ (lanes 0).1
      · exact sent_received_same r p ok hash who _ _ (lanes 1).1
      · exact sent_received_same r p ok hash who _ _ (lanes 2).1
      · exact sent_received_same r p ok hash who _ _ (lanes 3).1
      · exact sent_sent_same r p ok hash recSlot _ _ (lanes 0).2.1
      · exact sent_sent_same r p ok hash recSlot _ _ (lanes 1).2.1
      · exact sent_sent_same r p ok hash recSlot _ _ (lanes 2).2.1
      · exact sent_sent_same r p ok hash recSlot _ _ (lanes 3).2.1
    · let j : Fin 16 := ⟨i.val-9,by omega⟩
      have msg := sent_constant r p ok hash (⟨11+j.val,by omega⟩ : Fin bus) _ (pad j)
      have off : 11+j.val=2+i.val := by dsimp [j]; omega
      rw [List.getD_append_right _ _ _ _ (by omega),len]
      have cast (x : UInt64) : x.toNat.toUInt64=x := by simp
      simpa only [off,cast,j] using msg
  have value := fold_hash_call _ _ child ws (by omega) data
  dsimp only
  ext k hk
  let i : Fin 4 := ⟨k,hk⟩
  simp only [messageDigest,Vector.getElem_ofFn]
  exact (sent_received_same r p ok hash who (⟨27+i.val,by omega⟩ : Fin bus) ⟨120+i.val,by omega⟩
    (lanes i).2.2).symm.trans (value i)

/-- Squeezing each record consumes no proof scalar, permutes the previous
nine capacity words, and supplies the challenge used by the three products. -/
theorem fold_record_challenge {r : R1cs} {s t} (shape : FoldRecordPorts r s t) (width : 130 ≤ bus)
    (p : AbstractPermCS.Ports (Message bus) r.sends.size r.receives.size) (ok : (r.toConcrete bus).toAbstract.relation p)
    (child : KeccakCall (by omega) (p.send ⟨1,by omega⟩)) (old : KeccakState)
    (cap : ∀ j : Fin 9, old[16+j.val] = p.receive ⟨0,by omega⟩ ⟨92+j.val,by omega⟩) :
    let next := keccakF1600 (duplexInput ⟨old,[],none⟩)
    messageField (p.send ⟨1,by omega⟩) 27 (by omega) = challengeOf next ∧
      ∀ j : Fin 9, next[16+j.val] = p.receive ⟨0,by omega⟩ ⟨111+j.val,by omega⟩ := by
  obtain ⟨_,_,_,_,_,_,_,rate,caps,_⟩ := shape
  let who : Fin r.receives.size := ⟨0,by omega⟩
  let perm : Fin r.sends.size := ⟨1,by omega⟩
  obtain ⟨st,input,output⟩ := child.lanes _ _
  have lane (s : KeccakState) (i : Fin 25) : Keccak.lane s i.val = s[i.val] := by
    simp [Keccak.lane,Array.getD]
  have state : st=duplexInput ⟨old,[],none⟩ := by
    ext k hk
    have read := (input ⟨k,hk⟩).symm
    simp only [duplexInput,Vector.getElem_ofFn]
    split
    next h =>
      have wire := sent_constant r p ok perm (⟨2+k,by omega⟩ : Fin bus) 0 (rate ⟨k,h⟩)
      simpa [pendingLanes] using read.trans wire
    next h =>
      let j : Fin 9 := ⟨k-16,by omega⟩
      have pos : 16+j.val=k := by dsimp [j]; omega
      have offset : (⟨2+k,by omega⟩ : Fin bus) = ⟨18+j.val,by omega⟩ := Fin.ext (by change 2+k=18+j.val; omega)
      have wire := sent_received_same r p ok perm who (⟨18+j.val,by omega⟩ : Fin bus) ⟨92+j.val,by omega⟩ (caps j).1
      have saved := read.trans ((congrArg (p.send perm) offset).trans (wire.trans (cap j).symm))
      rw [lane old ⟨k,hk⟩]
      simpa only [pos] using saved
  dsimp only
  rw [← state]
  constructor
  · rw [challengeOf,ofLimbs_eq]
    change word_to_F128 _ + y * word_to_F128 _ = ofK _ + ofK _ * y
    rw [mul_comm _ y]
    exact congrArg₂ (fun lo hi ↦ word_to_F128 lo+y*word_to_F128 hi)
      ((output 0).trans (lane (keccakF1600 st) 0).symm) ((output 1).trans (lane (keccakF1600 st) 1).symm)
  · intro j
    have out := output (⟨16+j.val,by omega⟩ : Fin 25)
    simp only [← Nat.add_assoc] at out
    exact out.symm.trans (sent_received_same r p ok perm who _ _ (caps j).2)

end RCSModel.Recursive.Components
