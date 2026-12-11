module

public import RCSModel.Accumulator.Universal

/-! Deterministic public prefixes may create doom at their last public read.
They never escape doom and their residual specification starts at that root. -/
@[expose] public section
namespace RCSModel.Accumulator.PublicPrefix

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open TensorSemantics RomSpec
open scoped ENNReal

inductive ReadsOnly {α : Type} : VerifierProgram α → Type
  | ret (a : α) : ReadsOnly (.ret a)
  | read (k : E → VerifierProgram α) (all : ∀ x, ReadsOnly (k x)) : ReadsOnly (.read k)

noncomputable def ReadsOnly.bind {α β : Type} {p : VerifierProgram α} (only : ReadsOnly p)
    (f : α → VerifierProgram β) (all : ∀ a, ReadsOnly (f a)) : ReadsOnly (p >>= f) := by
  induction only with
  | ret a => exact all a
  | read k _ ih => exact .read _ ih

theorem ReadsOnly.scalar {α : Type} {p : VerifierProgram α} (only : ReadsOnly p) : ScalarOnly p := by
  induction only with
  | ret a => exact .ret a
  | read k _ ih => exact .read _ ih

noncomputable def reads_scalars (n : Nat) : ReadsOnly (VerifierProgram.readScalars n) := by
  induction n with
  | zero => exact .ret []
  | succ n ih =>
    exact (ReadsOnly.read _ (fun x ↦ .ret x)).bind _ (fun x ↦ ih.bind _ (fun xs ↦ .ret (x::xs)))

noncomputable def reads_many {α : Type} (p : VerifierProgram α) (only : ReadsOnly p) (n : Nat) : ReadsOnly (readMany p n) := by
  induction n with
  | zero => exact .ret []
  | succ n ih => exact only.bind _ (fun x ↦ ih.bind _ (fun xs ↦ .ret (x::xs)))

noncomputable def reads_point (s : Shape) (bits : Nat) : ReadsOnly (readPoint s bits) :=
  (reads_scalars bits).bind _ (fun _ ↦ (ReadsOnly.read _ (fun x ↦ .ret x)).bind _ (fun _ ↦ .ret _))

noncomputable def reads_operands (s : Shape) : ReadsOnly (readOperands s) :=
  (reads_scalars _).bind _ fun _ ↦ (reads_scalars _).bind _ fun _ ↦
    (reads_scalars _).bind _ fun _ ↦ (reads_scalars _).bind _ fun _ ↦
      (reads_scalars _).bind _ fun _ ↦ .ret _

noncomputable def reads_fresh (s : Shape) : ReadsOnly (readFresh s) :=
  (reads_operands s).bind _ fun _ ↦ (reads_scalars _).bind _ fun _ ↦
    (reads_scalars _).bind _ fun _ ↦ (reads_scalars _).bind _ fun _ ↦
      (ReadsOnly.read _ (fun x ↦ .ret x)).bind _ fun _ ↦ .ret _

noncomputable def reads_round : ReadsOnly readRound :=
  (reads_scalars _).bind _ fun _ ↦ (ReadsOnly.read _ (fun x ↦ .ret x)).bind _ fun _ ↦
    (reads_scalars _).bind _ fun _ ↦ (ReadsOnly.read _ (fun x ↦ .ret x)).bind _ fun _ ↦ .ret _

noncomputable def reads_child (s : Shape) : ReadsOnly (readChild s) := by
  refine (reads_point s _).bind _ fun _ ↦ (reads_fresh s).bind _ fun _ ↦
    (reads_point s _).bind _ fun _ ↦ (ReadsOnly.read _ (fun x ↦ .ret x)).bind _ fun flag ↦ ?_
  have rounds : ReadsOnly (if flag = 0 then (.ret [] : VerifierProgram (List RoundClaim)) else readMany readRound 12) := by
    split
    · exact .ret []
    · exact reads_many readRound reads_round 12
  exact rounds.bind _ fun _ ↦ .ret _

noncomputable def reads_children (s : Shape) : ReadsOnly (readChildren s) :=
  (ReadsOnly.read _ (fun x ↦ .ret x)).bind _ (fun count ↦ reads_many (readChild s) (reads_child s) (decodeCount count))

abbrev initial {α : Type} (p : VerifierProgram α) (post : α → List Ev → Prop) : List Ev → Prop :=
  match p with
  | .ret a => post a
  | _ => fun _ ↦ False

theorem ReadsOnly.after_cases {α : Type} {p : VerifierProgram α} (only : ReadsOnly p)
    (history : List Ev) (next : VerifierProgram α) (after : p.after history = some next) :
    (∃ a, next = .ret a) ∨ (∃ k, next = .read k) := by
  induction history generalizing p with
  | nil =>
    simp only [VerifierProgram.after,Option.some.injEq] at after
    subst next
    cases only with
    | ret a => exact .inl ⟨a,rfl⟩
    | read k _ => exact .inr ⟨k,rfl⟩
  | cons event rest ih =>
    cases only with
    | ret _ => cases event <;> simp [VerifierProgram.after] at after
    | read k all => cases event <;> simp [VerifierProgram.after] at after; exact ih (all _) after

def prefixD {α : Type} (p : VerifierProgram α) (post : α → List Ev → Prop) (h₀ l : List Ev) : Prop :=
  match p.after l with
  | some (.ret a) => post a (h₀++l)
  | _ => False

noncomputable def readSpec {α : Type} {p : VerifierProgram α} (only : ReadsOnly p)
    (post : α → List Ev → Prop) (ε T : ENNReal) (small : T ≤ ε) :
    Spec p (initial p post) post ε T T := by
  classical
  exact {
    D := prefixD p post
    V := fun h₀ l ↦ if prefixD p post h₀ l then min 1 T else 1
    le_one := by intro h₀ l; split_ifs; exact min_le_left _ _; exact le_rfl
    start_D := by
      intro h₀ pre
      unfold prefixD
      rw [VerifierProgram.after]
      cases only with
      | ret _ => simpa only [initial,List.append_nil] using pre
      | read _ _ => exact pre
    start_V := by
      intro h₀ pre
      have hd : prefixD p post h₀ [] := by
        unfold prefixD
        rw [VerifierProgram.after]
        cases only with
        | ret _ => simpa only [initial,List.append_nil] using pre
        | read _ _ => exact pre
      rw [ite_eq_left hd]
      exact min_le_right _ _
    read := by intro h₀ l k x reach after doomed; simp [prefixD,after] at doomed
    grind := by
      intro h₀ l bits k reach after
      obtain ⟨a,equal⟩ | ⟨f,equal⟩ := only.after_cases l _ after <;> contradiction
    commit := by
      intro h₀ l ht w r k word reach after
      obtain ⟨a,equal⟩ | ⟨f,equal⟩ := only.after_cases l _ after <;> contradiction
    sample := by
      intro h₀ l k reach after
      obtain ⟨a,equal⟩ | ⟨f,equal⟩ := only.after_cases l _ after <;> contradiction
    query := by
      intro h₀ l i ps k rows reach after
      obtain ⟨a,equal⟩ | ⟨f,equal⟩ := only.after_cases l _ after <;> contradiction
    moveEnd := by intro h₀ l q reach after move outside; rw [ite_eq_right outside]
    retEnd := by intro h₀ l a reach after outside; rw [ite_eq_right outside]
    retDoom := by intro h₀ l a reach after doomed; rw [ite_eq_left doomed]
    post := by intro h₀ l a reach after doomed; simpa only [prefixD,after] using doomed
    bound := by
      intro h₀ l reach nonempty move doomed
      rw [ite_eq_left doomed]
      exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (by norm_num))).trans
        ((min_le_right _ _).trans small)
  }

theorem readSpec_nil {α : Type} {p : VerifierProgram α} (only : ReadsOnly p)
    (post : α → List Ev → Prop) (ε T : ENNReal) (small : T ≤ ε) (history : List Ev) :
    (readSpec only post ε T small).D history [] ↔ initial p post history := by
  change prefixD p post history [] ↔ _
  unfold prefixD
  rw [VerifierProgram.after]
  cases only <;> simp only [initial,List.append_nil]

/-- At a completed public-input prefix the specification's doom is exactly its
postcondition, even if no earlier public-input prefix was doomed. -/
theorem readSpec_trace {α : Type} {p : VerifierProgram α} (only : ReadsOnly p)
    (post : α → List Ev → Prop) (ε T : ENNReal) (small : T ≤ ε)
    {values : List E} {a : α} (trace : ReadTrace p values a) (history : List Ev) :
    (readSpec only post ε T small).D history (values.map Ev.read) ↔ post a (history++values.map Ev.read) := by
  change prefixD p post history (values.map Ev.read) ↔ _
  unfold prefixD
  rw [trace.after]

end RCSModel.Accumulator.PublicPrefix
end
