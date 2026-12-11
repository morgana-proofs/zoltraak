module

public import RCSModel.Extraction.ComponentRelation
public import RCSModel.Soundness.KeccakPermutation
public import RCSModel.Soundness.TraceBalance

/-! Program-wide semantics of the checked sparse row compiler. An ordinary
visit supplies one word frame. An exceptional visit supplies a permutation
input and its public receipt. The permutation bus still compares multisets. -/

@[expose] public section
namespace RCSModel.Soundness.CompiledTrace

open Extraction.PermCS Extraction.PermCS.NativeAgreement R1CSKeccakPermCS
open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics

variable {source : CheckedProgram} {key : Standalone.Key}

private theorem layoutSize (cert : Certificate source key) :
    key.components.length = source.data.components.size := by
  have h := cert.layouts
  simp only [layoutsAgree,Bool.and_eq_true,beq_iff_eq] at h
  exact h.1

def layoutAt (cert : Certificate source key) (i : Fin source.toConcrete.n_components) : Layout :=
  key.components[i.val]'(by rw [layoutSize cert]; exact i.isLt)

theorem layoutAt_agrees (cert : Certificate source key) (i : Fin source.toConcrete.n_components) :
    layoutAgrees source.data.components[i.val] (layoutAt cert i) = true := by
  have h := cert.layouts
  simp only [layoutsAgree,Bool.and_eq_true,List.all_eq_true] at h
  have hi : i.val < (source.data.components.toList.zip key.components).length := by
    simp only [List.length_zip,Array.length_toList,layoutSize cert,min_self]
    exact i.isLt
  simpa only [layoutAt,List.getElem_zip,Array.getElem_toList] using
    h.2 _ (List.getElem_mem hi)

def localRule (cfg : ProgramConfig) (layout : Layout) (id : Nat) :
    Extraction.PermCS.Component → AbstractPermCS.Component (Message cfg.bus_words)
  | .r1cs c => ⟨c.sends.size,c.receives.size,fun p ↦ ∃ w, Visit (cfg := cfg) c layout id w p⟩
  | .keccak => ⟨0,1,fun p ↦ ∃ state : KeccakState, p.receive 0 = Fin.rightpad cfg.bus_words 0
      (Fin.cons 0 (Fin.cons id.toUInt64 (Fin.append (fun i : Fin 25 ↦ state[i.val])
        (fun i : Fin 25 ↦ (keccakF1600 state)[i.val]))))⟩

private theorem sameRule (cfg : ProgramConfig) (layout : Layout) (id : Nat) (r : Extraction.PermCS.Component)
    (valid : r.WellFormed cfg) (same : layoutAgrees r layout = true) :
    localRule cfg layout id r =
      match r.toConcrete cfg valid with
      | .r1cs c => c.toAbstract
      | .keccak fits => keccakComponent id.toUInt64 fits := by
  cases r with
  | r1cs c =>
    simp only [localRule,Extraction.PermCS.Component.toConcrete]
    exact congrArg (AbstractPermCS.Component.mk c.sends.size c.receives.size)
      (funext fun p ↦ propext (visit_iff c valid layout same id p))
  | keccak =>
    simp only [localRule,Extraction.PermCS.Component.toConcrete]
    exact congrArg (AbstractPermCS.Component.mk 0 1)
      (funext fun p ↦ propext (KeccakPermutation.receipt_iff id.toUInt64 valid.1 p).symm)

def program (cert : Certificate source key) :
    AbstractPermCS.Program (Message source.data.config.bus_words) source.toConcrete.n_components :=
  fun i ↦ localRule source.data.config (layoutAt cert i) i.val source.data.components[i.val]

/-- Whole-program equality transports bounded traces, including visit
multiplicities and all port messages, in either direction. -/
theorem program_eq (cert : Certificate source key) : program cert = source.toConcrete.toAbstract := by
  funext i
  have valid := source.valid.2.2.2.2.2.2 i
  have rule := sameRule source.data.config (layoutAt cert i) i.val source.data.components[i.val] valid
    (layoutAt_agrees cert i)
  have fit : i.val < UInt64.size := lt_of_lt_of_le i.isLt source.toConcrete.ids_fit
  have name : i.val.toUInt64 = UInt64.ofNatLT i.val fit := by
    apply UInt64.toNat_inj.mp
    simp [Nat.mod_eq_of_lt fit]
  rw [name] at rule
  unfold program Program.toAbstract
  apply rule.trans
  have co : source.toConcrete.components i = source.data.components[i.val].toConcrete source.data.config valid := rfl
  rw [co]
  cases source.data.components[i.val].toConcrete source.data.config valid <;> rfl


theorem accepts_iff (cert : Certificate source key) (statement : Statement source.data.config) :
    AbstractPermCS.AcceptsWithin (program cert) (2^source.data.config.log_max_instances_per_component) statement ↔
      source.toConcrete.Accepts statement := by
  rw [program_eq]
  rfl

end RCSModel.Soundness.CompiledTrace
