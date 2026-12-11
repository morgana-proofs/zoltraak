module

public import RCSModel.Soundness.ComponentGrid
public import RCSModel.Soundness.CompiledTrace
public import RCSModel.Soundness.OpeningWeight

/-! Every physical column named by an ordinary component fits the native key.
Its value is the corresponding bit or word of a single recovered frame. -/
@[expose] public section
namespace RCSModel.Soundness.GateCube

open LeanVM.Parameters LeanVM.Protocol.Verifier
open RCSModel.Extraction.PermCS RCSModel.Extraction.PermCS.NativeAgreement Tiling

private theorem fold_width {α : Type} (f : α → Nat) (xs : List α) (n : Nat) :
    n ≤ xs.foldl (fun x a ↦ max x (f a)) n ∧
    ∀ a ∈ xs, f a ≤ xs.foldl (fun x a ↦ max x (f a)) n := by
  induction xs generalizing n with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := ih (max n (f a))
    refine ⟨(Nat.le_max_left ..).trans head,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact (Nat.le_max_right ..).trans head
    · exact tail x mem

theorem columns_fit {source : CheckedProgram} {k : Standalone.Key} (cert : Certificate source k)
    (id : Nat) (c : R1cs) (l : Standalone.Component)
    (sourceAt : source.data.components[id]?=some (.r1cs c)) (keyAt : k.components[id]?=some l) :
    64*c.bitWords+(c.witnessWords-c.bitWords) ≤ 2^k.inputBits ∧ layoutAgrees (.r1cs c) l = true := by
  obtain ⟨hi,a⟩ := Array.getElem?_eq_some_iff.mp sourceAt
  obtain ⟨hj,b⟩ := List.getElem?_eq_some_iff.mp keyAt
  let pairs := source.data.components.toList.zip k.components
  have inside : id < pairs.length := by simp [pairs,hi,hj]
  have hit : ((.r1cs c,l) : Extraction.PermCS.Component × Standalone.Component) ∈ pairs := by
    have mem := List.getElem_mem (l := pairs) inside
    simpa only [pairs,List.getElem_zip,Array.getElem_toList,a,b] using mem
  have h := cert.layouts
  simp only [layoutsAgree,Bool.and_eq_true,List.all_eq_true] at h
  have agrees := h.2 _ hit
  let width := fun p : Extraction.PermCS.Component × Standalone.Component ↦ sourceWidth p.1 p.2
  have dim := cert.shape.2.2.2.2.2.2.1
  have bound := (fold_width width pairs 0).2 _ hit
  have keyWidth : sourceWidth (.r1cs c) l ≤ 2^k.inputBits := by
    rw [dim]
    exact bound.trans (le_two_pow_log2Ceil _)
  refine ⟨?_,agrees⟩
  unfold layoutAgrees at agrees
  cases prefixEq : l.booleanWords with
  | some p =>
    simp [prefixEq] at agrees
    have eq : p=c.bitWords := by grind
    simpa [sourceWidth,prefixEq,eq] using keyWidth
  | none =>
    cases view : l.view with
    | bit =>
      simp [prefixEq,view] at agrees
      have eq : c.bitWords=c.witnessWords := by grind
      simpa [sourceWidth,prefixEq,view,eq,Nat.mul_comm] using keyWidth
    | word =>
      simp [prefixEq,view] at agrees
      have eq : c.bitWords=0 := by grind
      simpa [sourceWidth,prefixEq,view,eq] using keyWidth

theorem scalar_as_native {source : CheckedProgram} {s : Standalone.Layout} (cert : Certificate source s.key)
    (ok : s.valid=true) (key : s.key.admissible=true) (c : R1cs) (l : Standalone.Component)
    (y : Fin (2^s.header.instanceBits.toNat)) (z : Fin (2^s.key.componentBits))
    (src : source.data.components[z.val]?=some (.r1cs c)) (look : s.key.components[z.val]?=some l)
    (w : Nat → UInt64) (j : Nat) (bound : j<64*c.bitWords+c.witnessWords-c.bitWords)
    (size : c.bitWords ≤ c.witnessWords) :
    scalar s w y z j = readNative c.bitWords (componentWords s c w y z) j := by
  obtain ⟨capacity,view⟩ := columns_fit cert z c l src look
  have inside : j < 2^s.key.inputBits := by omega
  rw [readNative_eq_columnRead s c w y z j size bound]
  exact mixed_read_column ok key c l w j y z look inside y.isLt z.isLt
    (source_column_view c l view j bound)

end RCSModel.Soundness.GateCube
end
