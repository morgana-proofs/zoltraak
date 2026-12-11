module

public import RCSModel.Soundness.GateCube
public import RCSModel.Extraction.ComponentRelation

/-! Isolate a single exported component from the native universal matrix at a
Boolean component address. Both the ordinary block and fixed exceptional block
are covered by the same checked source/key certificate. -/
@[expose] public section
namespace RCSModel.Soundness.GateCube

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Extraction.PermCS RCSModel.Extraction.PermCS.NativeAgreement
open RCSModel.Standalone RCSModel.Accumulator.TensorSemantics MatrixAction ScheduledChannels

def ordinaryBlock (k : Standalone.Key) (c : Extraction.PermCS.Component) (id : Nat) : List Standalone.Entry :=
  match c with
  | .keccak => []
  | .r1cs src =>
    match k.components[id]? with
    | none => []
    | some l => lowerComponent id (2^(log2Ceil k.tupleWords)) src l

def receiptBlock (c : Extraction.PermCS.Component) (id : Nat) : List Standalone.Entry :=
  match c with
  | .keccak => keccakEntries id
  | .r1cs _ => []

theorem ordinary_owner (k : Standalone.Key) (c : Extraction.PermCS.Component) (id : Nat) :
    ∀ e ∈ ordinaryBlock k c id, e.component=id := by
  cases c with
  | keccak => simp [ordinaryBlock]
  | r1cs src =>
    cases look : k.components[id]? with
    | none => simp [ordinaryBlock,look]
    | some layout =>
      intro e mem
      simp only [ordinaryBlock,look,lowerComponent,List.append_assoc,List.mem_append] at mem
      rcases mem with bits | fields | ports
      · obtain ⟨side,_,sub⟩ := List.mem_flatMap.mp bits
        obtain ⟨⟨row,i⟩,_,src⟩ := List.mem_flatMap.mp sub
        exact (boolean_tagged _ _ _ _ e src).1
      · obtain ⟨⟨row,i⟩,_,sub⟩ := List.mem_flatMap.mp fields
        obtain ⟨⟨form,side⟩,_,src⟩ := List.mem_flatMap.mp sub
        exact (native_tagged _ _ _ _ e src).1
      · obtain ⟨⟨side,slots⟩,_,sub⟩ := List.mem_flatMap.mp ports
        obtain ⟨⟨slot,i⟩,_,row⟩ := List.mem_flatMap.mp sub
        obtain ⟨⟨word,j⟩,_,src⟩ := List.mem_flatMap.mp row
        exact (port_tagged _ _ _ _ _ e src).1

theorem receipt_owner (c : Extraction.PermCS.Component) (id : Nat) :
    ∀ e ∈ receiptBlock c id, e.component=id := by
  cases c with
  | r1cs => simp [receiptBlock]
  | keccak => exact fun e he ↦ (KeyShape.fixed_entry id e he).2.2

theorem block_pick {α : Type} (cs : List α) (blocks : α → Nat → List Standalone.Entry) (z : Nat)
    (owner : ∀ c i e, e ∈ blocks c i → e.component=i) (M : Standalone.Entry → E)
    (elsewhere : ∀ e : Standalone.Entry, e.component ≠ z → M e=0) :
    ((cs.zipIdx.flatMap (fun (c,i) ↦ blocks c i)).map M).sum =
      (cs[z]?.map (fun c ↦ ((blocks c z).map M).sum)).getD 0 := by
  rw [flat_sum]
  have tab : (cs.zipIdx.map fun (c,i) ↦ ((blocks c i).map M).sum) =
      List.ofFn (fun j : Fin cs.length ↦ ((blocks cs[j] j).map M).sum) := by
    apply List.ext_getElem <;> simp
  rw [tab,List.sum_ofFn]
  have vanish (j : Fin cs.length) (ne : j.val≠z) : ((blocks cs[j] j).map M).sum=0 := by
    have term (e : Standalone.Entry) (he : e ∈ blocks cs[j] j) : M e=0 :=
      elsewhere e (by rwa [owner _ _ _ he])
    rw [List.map_congr_left term]
    simp
  by_cases inside : z<cs.length
  · let j : Fin cs.length := ⟨z,inside⟩
    rw [Finset.sum_eq_single j]
    · simp [List.getElem?_eq_getElem inside,j]
    · intro b _ ne
      exact vanish b (fun same ↦ ne (Fin.ext same))
    · simp
  · rw [List.getElem?_eq_none (by omega)]
    exact Finset.sum_eq_zero fun j _ ↦ vanish j (by have := j.isLt; omega)

theorem certified_block {source : CheckedProgram} {s : Standalone.Layout} (cert : Certificate source s.key)
    (id : Nat) (c : Extraction.PermCS.Component) (kind : source.data.components[id]?=some c)
    (M : Standalone.Entry → E) (other : ∀ e : Standalone.Entry, e.component ≠ id → M e=0) :
    (s.key.allEntries.map M).sum =
      ((ordinaryBlock s.key c id).map M).sum + ((receiptBlock c id).map M).sum := by
  rw [cert.allEntries_eq,List.map_append,List.sum_append]
  have val := block_pick source.data.components.toList (ordinaryBlock s.key) id (ordinary_owner s.key) M other
  have fixed := block_pick source.data.components.toList receiptBlock id receipt_owner M other
  simp only [Array.getElem?_toList,kind,Option.map_some,Option.getD_some] at val fixed
  exact congrArg₂ (·+·) val fixed

theorem component_channel {source : CheckedProgram} {s : Standalone.Layout} (cert : Certificate source s.key)
    (valid : s.valid=true) (key : s.key.admissible=true) (w : Nat → UInt64) (ch : Fin 8)
    (y : Fin (2^s.header.instanceBits.toNat)) (z : Fin (2^s.key.componentBits))
    (a : Fin (2^s.key.outputBits)) (t : Fin (2^s.key.slotBits)) (gamma : List E)
    (live : y.val < (s.statement.counts.getD z.val 0).toNat) (c : Extraction.PermCS.Component)
    (kind : source.data.components[z.val]? = some c) :
    let read := weighted (rowWeight s z ch a t gamma) (scalar s w y)
    channelValue s w (rows (booleanPoint s.header.instanceBits.toNat y) (booleanPoint s.key.componentBits z)
      (booleanPoint s.key.outputBits a) (booleanPoint s.key.slotBits t) gamma []) ch =
      ((ordinaryBlock s.key c z).map read).sum + ((receiptBlock c z).map read).sum := by
  intro read
  rw [live_channel s valid key w ch y z a t gamma live]
  exact certified_block cert z c kind read (fun e ne ↦ by simp [read,weighted,rowWeight,ne])

end RCSModel.Soundness.GateCube
end
