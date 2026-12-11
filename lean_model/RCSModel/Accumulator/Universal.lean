module

public import RCSModel.Accumulator.ChildHeader

/-! One fixed program for all bounded, wellformed child lists. The native
accumulator is precisely its residual node after the virtual public prefix. -/
@[expose] public section
namespace RCSModel.Accumulator.PublicPrefix

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open TensorSemantics RomSpec

theorem ReadTrace.reach_from {α β : Type} {p : VerifierProgram α} {values : List E} {a : α}
    (trace : ReadTrace p values a) (f : α → VerifierProgram β) (P : VerifierProgram β)
    (history : List Ev) (reach : P.Reachable history) (node : P.after history = some (p >>= f)) :
    P.Reachable (history++values.map Ev.read) := by
  induction trace generalizing history with
  | ret a => simpa only [List.map_nil,List.append_nil] using reach
  | read x k trace ih =>
    have step : P.after history = some (.read (fun y ↦ k y >>= f)) := node
    have first : P.Reachable (history++[Ev.read x]) := .read x reach step
    have next : P.after (history++[Ev.read x]) = some (k x >>= f) := by
      rw [VerifierProgram.after_append_single _ step]
      rw [VerifierProgram.after,VerifierProgram.after]
    simpa only [List.map_cons,List.append_assoc,List.singleton_append] using ih (history++[Ev.read x]) first next

theorem ReadTrace.reach_bind {α β : Type} {p : VerifierProgram α} {values : List E} {a : α}
    (trace : ReadTrace p values a) (f : α → VerifierProgram β) :
    (p >>= f).Reachable (values.map Ev.read) := by
  simpa only [List.nil_append] using trace.reach_from f (p >>= f) [] .nil (by rw [VerifierProgram.after])

theorem boundary_reads (values : List E) : Boundary (values.map Ev.read) := by
  induction values using List.reverseRecOn with
  | nil => trivial
  | append_singleton values x _ => simp [List.map_append,Boundary]

theorem grind_reads (values : List E) : grindBits (values.map Ev.read) = 0 := by
  induction values using List.reverseRecOn with
  | nil => rfl
  | append_singleton values x _ => simp [List.map_append,grindBits]

theorem commits_reads (values : List E) : commits (values.map Ev.read) = [] := by
  induction values with
  | nil => rfl
  | cons x xs ih => exact ih

noncomputable def program (s : Shape) (tensor keccak : List SparseEntry) : VerifierProgram Bool :=
  readChildren s >>= fun children ↦ decisionProgram s children tensor keccak

def root (s : Shape) (children : List FoldChild) : List Ev := (encodeChildren s children).map Ev.read

theorem after_root (s : Shape) (tensor keccak : List SparseEntry) (children : List FoldChild)
    (bound : children.length < UInt64.size) (well : ∀ child ∈ children, child.WellFormed s) :
    (program s tensor keccak).after (root s children) = some (decisionProgram s children tensor keccak) := by
  have after := (read_children s children bound well).after_bind
    (fun cs ↦ decisionProgram s cs tensor keccak) []
  simpa only [program,root,List.append_nil,VerifierProgram.after] using after

/-- The same universal verifier program serves every child list. Its public
prefix is a valid compiler root, and none of its scalars consume proof bytes. -/
theorem root_ok (s : Shape) (tensor keccak : List SparseEntry) (children : List FoldChild)
    (bound : children.length < UInt64.size) (well : ∀ child ∈ children, child.WellFormed s) :
    RootOk (program s tensor keccak) (root s children) := by
  refine ⟨(read_children s children bound well).reach_bind _,boundary_reads _,grind_reads _,commits_reads _,?_⟩
  rw [after_root s tensor keccak children bound well]
  rfl

/-- No change to the deployed proof parser is required: the native decision
program is exactly nodeAt at the associated public-input root. -/
theorem nodeAt_root (s : Shape) (tensor keccak : List SparseEntry) (children : List FoldChild)
    (bound : children.length < UInt64.size) (well : ∀ child ∈ children, child.WellFormed s) :
    nodeAt (program s tensor keccak) (root s children) = decisionProgram s children tensor keccak := by
  unfold nodeAt
  rw [after_root s tensor keccak children bound well]
  rfl

end RCSModel.Accumulator.PublicPrefix
end
