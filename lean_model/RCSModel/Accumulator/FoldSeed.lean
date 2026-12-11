module

public import RCSModel.Accumulator.SeedPermutation

/-! Finite hash-step descriptions of the actual accumulator record/link chain.
The input relabeling affects only the proof's oracle view, not native encoding. -/
@[expose] public section
namespace RCSModel.Accumulator.FoldSeed

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.KeccakHash

abbrev Record := Nat × List E

def words (data : List UInt64) : Bytes := data.flatMap wordBytes

def seedData (s : Shape) (count : Nat) : Bytes := words ([foldSeed]++s.programId.toList++[count.toUInt64])

def recordData (record : Record) : Bytes := words
  ([foldRecord,record.1.toUInt64,record.2.length.toUInt64]++
    record.2.flatMap fun x ↦ [(x.limb 0).lane,(x.limb 1).lane])

def linkData (previous encoded : Digest256) : Bytes := words ([foldLink]++previous.toList++encoded.toList)

def linkInput (answers : List Digest256) : Bytes :=
  linkData (answers.getD (answers.length-2) default) (answers.getD (answers.length-1) default)

def steps (records : List Record) : List (List Digest256 → Bytes) :=
  records.flatMap fun record ↦ [fun _ ↦ recordData record,linkInput]

def native (s : Shape) (children : List FoldChild) : Seed where
  hs := (fun _ ↦ seedData s children.length)::steps (children.flatMap FoldChild.records)
  fin := fun answers ↦ seedInput s.programId (answers.getLastD default)

noncomputable def relabeled (s : Shape) (children : List FoldChild) : Seed where
  hs := (native s children).hs
  fin := fun answers ↦ SeedPermutation.input ((native s children).fin answers)

theorem relabeled_fin (s : Shape) (children : List FoldChild) (answers : List Digest256) :
    (relabeled s children).fin answers = seedInput (answers.getLastD default) s.programId := by
  simpa only [relabeled,native] using SeedPermutation.input_seed s.programId (answers.getLastD default)

theorem relabeled_cap (s : Shape) (children : List FoldChild) (answers : List Digest256) :
    capOf ((relabeled s children).fin answers) = 0 := by
  rw [relabeled_fin,capOf_seedInput]

theorem linkInput_append (earlier : List Digest256) (previous encoded : Digest256) :
    linkInput (earlier++[previous,encoded]) = linkData previous encoded := by
  unfold linkInput
  have first : (earlier++[previous,encoded]).length-2 = earlier.length := by simp
  have second : (earlier++[previous,encoded]).length-1 = earlier.length+1 := by simp
  rw [first,second]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append,
    show ¬earlier.length+1 < earlier.length by omega,
    Nat.lt_irrefl,ite_false,Nat.sub_self,Nat.add_sub_cancel_left,List.getElem?_cons_zero,
    List.getElem?_cons_succ,Option.getD_some]

def foldRecords {m : Type → Type} [Monad m] (H : Bytes → m Digest256)
    (records : List Record) (initial : Digest256) : m Digest256 :=
  records.foldlM (fun digest record ↦ do
    let encoded ← H (recordData record)
    H (linkData digest encoded)) initial

theorem foldRecords_append {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m Digest256)
    (left right : List Record) (initial : Digest256) :
    foldRecords H (left++right) initial = (do let middle ← foldRecords H left initial; foldRecords H right middle) := by
  simp only [foldRecords,List.foldlM_append]

theorem run_steps {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m Digest256)
    (records : List Record) (earlier : List Digest256) (initial : Digest256) :
    (do let answers ← Seed.hsRun H (steps records) (earlier++[initial]); pure (answers.getLastD default)) =
      foldRecords H records initial := by
  induction records generalizing earlier initial with
  | nil => simp [steps,Seed.hsRun,foldRecords]
  | cons record records ih =>
    simp only [steps,List.flatMap_cons,List.cons_append,List.nil_append,Seed.hsRun,foldRecords,List.foldlM_cons,bind_assoc]
    apply congrArg (fun continuation ↦ H (recordData record) >>= continuation)
    funext encoded
    have same : (earlier++[initial])++[encoded] = earlier++[initial,encoded] := by simp
    rw [same,linkInput_append]
    apply congrArg (fun continuation ↦ H (linkData initial encoded) >>= continuation)
    funext next
    exact ih (earlier++[initial,encoded]) next

theorem digest_eq_records {m : Type → Type} [Monad m] [LawfulMonad m] (H : Bytes → m Digest256)
    (s : Shape) (children : List FoldChild) :
    Oracle.foldDigestUsing H s children = (do
      let initial ← H (seedData s children.length)
      foldRecords H (children.flatMap FoldChild.records) initial) := by
  unfold Oracle.foldDigestUsing
  apply congrArg (fun continuation ↦ H (seedData s children.length) >>= continuation)
  funext initial
  induction children generalizing initial with
  | nil => rfl
  | cons child children ih =>
    simp only [List.foldlM_cons,List.flatMap_cons,foldRecords_append]
    apply congrArg (fun continuation ↦ foldRecords H child.records initial >>= continuation)
    exact funext ih

/-- Executing the finite seed description is exactly the deployed chained hash
and the original seed permutation, in any lawful oracle monad. -/
theorem native_run {m : Type → Type} [Monad m] [LawfulMonad m]
    (H : Bytes → m Digest256) (F : KeccakState → m KeccakState) (s : Shape) (children : List FoldChild) :
    (native s children).run H F = (do
      let digest ← Oracle.foldDigestUsing H s children
      F (seedInput s.programId digest)) := by
  rw [digest_eq_records]
  simp only [Seed.run,native,Seed.hsRun,bind_assoc]
  apply congrArg (fun continuation ↦ H (seedData s children.length) >>= continuation)
  funext initial
  have eval := run_steps H (children.flatMap FoldChild.records) [] initial
  simp only [List.nil_append] at eval
  have mapped := congrArg (fun result ↦ result >>= fun digest ↦ F (seedInput s.programId digest)) eval
  simpa only [bind_assoc,pure_bind,List.nil_append] using mapped

theorem relabeled_run {m : Type → Type} [Monad m] [LawfulMonad m]
    (H : Bytes → m Digest256) (F : KeccakState → m KeccakState) (s : Shape) (children : List FoldChild) :
    (relabeled s children).run H (fun state ↦ F (SeedPermutation.input state)) = (native s children).run H F := by
  simp only [Seed.run,relabeled,SeedPermutation.input_involutive]

end RCSModel.Accumulator.FoldSeed
end
