module

public import RCSModel.Recursive.ComponentsFoldSumcheck
public import RCSModel.Recursive.FoldHash
public import Mathlib.Data.List.GetD

/-! Initial fold digest, transcript seeding permutation and first child
cursor for the actual root. The final child digest that seeds Fiat–Shamir is
read from the same cursor as the initial sumcheck claim. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

def foldCursorTag : Nat := 7161968533139833682

def FoldSeedPorts (r : R1cs) (s : 46 ≤ r.sends.size) (t : 2 ≤ r.receives.size) : Prop :=
  let hash := fun i ↦ r.sends[0].getD i (.constant 0)
  let perm := fun i ↦ r.sends[1].getD i (.constant 0)
  let first := fun i ↦ r.sends[2].getD i (.constant 0)
  let out := fun i ↦ r.receives[0].getD i (.constant 0)
  let last := fun i ↦ r.receives[1].getD i (.constant 0)
  hash 0 = .constant 0 ∧ hash 1 = .constant 19 ∧ perm 0 = .constant 0 ∧ perm 1 = .constant 19 ∧
    hash 2 = .constant Accumulator.foldSeed.toNat ∧ (∀ i : Fin 4, hash (3+i.val) = out (2+i.val)) ∧
    hash 7 = out 1 ∧ (∀ i : Fin 19, hash (8+i.val) = .constant ((shortTrailer 6).getD i.val 0).toNat) ∧
    (∀ i : Fin 4, perm (2+i.val) = out (2+i.val)) ∧ (∀ i : Fin 4, perm (6+i.val) = last (97+i.val)) ∧
    (∀ i : Fin 17, perm (10+i.val) = .constant 0) ∧
    first 0 = .constant foldCursorTag ∧ last 0 = .constant foldCursorTag ∧ first 1 = .constant 0 ∧ last 1 = out 1 ∧
    (∀ i : Fin 9, first (88+i.val) = perm (43+i.val)) ∧ (∀ i : Fin 4, first (97+i.val) = hash (27+i.val)) ∧
    ∀ i : Fin 6, first (101+i.val) = .constant 0

instance (r : R1cs) (s : 46 ≤ r.sends.size) (t : 2 ≤ r.receives.size) : Decidable (FoldSeedPorts r s t) := by
  unfold FoldSeedPorts
  infer_instance

def certifyFoldSeed (root : CertifiedFoldRoot source) : Except String (PLift (FoldSeedPorts root.root.component root.sends root.receives)) :=
  if ok : FoldSeedPorts root.root.component root.sends root.receives then .ok ⟨ok⟩
  else .error "recursive fold digest, Fiat–Shamir seed or initial cursor changed"

theorem fold_seed_hash {r : R1cs} {s t} (shape : FoldSeedPorts r s t) (width : 108 ≤ bus)
    (p : AbstractPermCS.Ports (Message bus) r.sends.size r.receives.size) (ok : (r.toConcrete bus).toAbstract.relation p)
    (call : KeccakCall (by omega) (p.send ⟨0,by omega⟩)) :
    let out := p.receive ⟨0,by omega⟩
    let pid := Vector.ofFn (fun i : Fin 4 ↦ out ⟨2+i.val,by omega⟩)
    ∀ i : Fin 4, p.send ⟨2,by omega⟩ ⟨97+i.val,by omega⟩ = (Id.run (Accumulator.hashWordsWith
      (m := Id) keccakF1600 ([Accumulator.foldSeed] ++ pid.toList ++ [out ⟨1,by omega⟩])))[i.val] := by
  obtain ⟨_,_,_,_,domain,keys,count,pad,_,_,_,_,_,_,_,_,digest,_⟩ := shape
  let out : Fin r.receives.size := ⟨0,by omega⟩
  let hash : Fin r.sends.size := ⟨0,by omega⟩
  let first : Fin r.sends.size := ⟨2,by omega⟩
  let pid := Vector.ofFn (fun i : Fin 4 ↦ p.receive out ⟨2+i.val,by omega⟩)
  let ws := [Accumulator.foldSeed] ++ pid.toList ++ [p.receive out ⟨1,by omega⟩]
  have len : ws.length = 6 := by simp [ws]
  have data (i : Fin 25) : p.send hash ⟨2+i.val,by omega⟩ = (ws++shortTrailer ws.length).getD i.val 0 := by
    rw [len]
    by_cases body : i.val < 6
    · obtain h|h|h|h|h|h := (show i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 by omega)
      all_goals simp only [h]
      all_goals first
        | exact sent_constant r p ok hash _ Accumulator.foldSeed.toNat domain
        | exact sent_received_same r p ok hash out _ _ (keys 0)
        | exact sent_received_same r p ok hash out _ _ (keys 1)
        | exact sent_received_same r p ok hash out _ _ (keys 2)
        | exact sent_received_same r p ok hash out _ _ (keys 3)
        | exact sent_received_same r p ok hash out _ _ count
    · let j : Fin 19 := ⟨i.val-6,by omega⟩
      have eq := sent_constant r p ok hash (⟨8+j.val,by omega⟩ : Fin bus) _ (pad j)
      have off : 8+j.val = 2+i.val := by dsimp [j]; omega
      rw [List.getD_append_right _ _ _ _ (by omega),len]
      have cast (a : UInt64) : a.toNat.toUInt64 = a := by simp
      simpa only [off,cast,j] using eq
  dsimp only
  intro i
  exact (sent_sent_same r p ok first hash _ _ (digest i)).trans (fold_hash_call _ _ call ws (by omega) data i)

theorem fold_seed_cursor {r : R1cs} {s t} (shape : FoldSeedPorts r s t) (width : 108 ≤ bus)
    (p : AbstractPermCS.Ports (Message bus) r.sends.size r.receives.size) (ok : (r.toConcrete bus).toAbstract.relation p)
    (perm : KeccakCall (by omega) (p.send ⟨1,by omega⟩)) :
    let first := p.send ⟨2,by omega⟩
    let out := p.receive ⟨0,by omega⟩
    let last := p.receive ⟨1,by omega⟩
    let pid := Vector.ofFn (fun i : Fin 4 ↦ out ⟨2+i.val,by omega⟩)
    let digest := Vector.ofFn (fun i : Fin 4 ↦ last ⟨97+i.val,by omega⟩)
    first ⟨1,by omega⟩ = 0 ∧ last ⟨1,by omega⟩ = out ⟨1,by omega⟩ ∧
    (∀ i : Fin 6, first ⟨101+i.val,by omega⟩ = 0) ∧
    ∀ i : Fin 9, first ⟨88+i.val,by omega⟩ = (keccakF1600 (seedInput pid digest))[16+i.val] := by
  obtain ⟨_,_,_,_,_,_,_,_,keys,dig,pad,_,_,zero,finalIndex,cap,_,clear⟩ := shape
  let first : Fin r.sends.size := ⟨2,by omega⟩
  let call : Fin r.sends.size := ⟨1,by omega⟩
  let out : Fin r.receives.size := ⟨0,by omega⟩
  let last : Fin r.receives.size := ⟨1,by omega⟩
  let pid := Vector.ofFn (fun i : Fin 4 ↦ p.receive out ⟨2+i.val,by omega⟩)
  let digest := Vector.ofFn (fun i : Fin 4 ↦ p.receive last ⟨97+i.val,by omega⟩)
  obtain ⟨frame,_,bind⟩ := port_bindings r p ok
  have count : p.receive last ⟨1,by omega⟩ = p.receive out ⟨1,by omega⟩ := by
    apply word_to_F128_injective
    rw [bind last,bind out]
    exact congrArg (fun a ↦ evalWord a frame) finalIndex
  refine ⟨sent_constant r p ok first _ 0 zero,count,fun i ↦ sent_constant r p ok first _ 0 (clear i),?_⟩
  obtain ⟨state,input,answer⟩ := perm.lanes _ _
  have seed : state = seedInput pid digest := by
    ext k hk
    have raw := (input ⟨k,hk⟩).symm
    simp only [seedInput,Vector.getElem_ofFn]
    split
    next h =>
      have eq := sent_received_same r p ok call out (⟨2+k,by omega⟩ : Fin bus) ⟨2+k,by omega⟩ (keys ⟨k,h⟩)
      exact raw.trans (by simpa only [pid,Vector.getElem_ofFn,Fin.val_mk,call] using eq)
    next h =>
      split
      next h' =>
        let i : Fin 4 := ⟨k-4,by omega⟩
        have index : 6+i.val = 2+k := by dsimp [i]; omega
        have eq := sent_received_same r p ok call last (⟨6+i.val,by omega⟩ : Fin bus) ⟨97+i.val,by omega⟩ (dig i)
        exact raw.trans (by simpa only [index,digest,Vector.getElem_ofFn,Fin.val_mk,call,i] using eq)
      next h' =>
        let i : Fin 17 := ⟨k-8,by omega⟩
        have index : 10+i.val=2+k := by dsimp [i]; omega
        have z := sent_constant r p ok call (⟨10+i.val,by omega⟩ : Fin bus) 0 (pad i)
        have shift : (⟨2+k,by omega⟩ : Fin bus) = ⟨10+i.val,by omega⟩ := Fin.ext index.symm
        exact raw.trans ((congrArg (p.send call) shift).trans (z.trans rfl))
  intro i
  have result := answer (⟨16+i.val,by omega⟩ : Fin 25)
  simp only [Fin.val_mk,← Nat.add_assoc,seed] at result
  exact (sent_sent_same r p ok first call _ _ (cap i)).trans result

end RCSModel.Recursive.Components
