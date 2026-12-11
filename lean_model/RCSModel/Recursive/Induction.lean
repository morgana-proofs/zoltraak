module

public import RCSModel.Recursive.Partition

/-! Recursion on the number of public signer rows. The two hypotheses name the precise
local proof obligations that the execution and folding security reductions must supply. -/

@[expose] public section

namespace RCSModel.Recursive

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open RCSModel.Accumulator (FoldChild MatrixPair)

def TrueChild (k : Standalone.Key) (c : FoldChild) : Prop :=
  Decides k c.inherited ∧ c.fresh.programId = k.programId ∧
  c.fresh.value = k.freshValue c.fresh ∧
  ∀ r ∈ c.keccak, r.value = dot (keccakLinearTranspose
    ((List.range 1600).map (fun j ↦ r.outputWeight (selectorPoint j 11)))) ((eqKernel r.input).take 1600)

/-- With locally sound folds and child openings, the walk can only certify signed rows.
The strict-size hypothesis rules out using a proof of the current node as its own child. -/
theorem node_signed_of_local_soundness (k : Standalone.Key)
    (foldSound : ∀ {children out}, Finish k children out → Decides k out →
      ∀ c ∈ children, TrueChild k c)
    (openSound : ∀ (c : Child k) (o : FoldChild), c.openProof = some o → TrueChild k o →
      Node k c.publicData.signers.toList o.inherited) :
    ∀ (rows : List Row) (out : MatrixPair), Node k rows out → Decides k out → ∀ r ∈ rows, Signed r := by
  intro rows
  induction rows using (measure (fun rs : List Row ↦ rs.length)).wf.induction with
  | h rows ih =>
    rintro out ⟨parts,children,walk,segments,finish⟩ valid
    apply (walk.check_parts_iff Signed).mp
    have proper (chunk : List Row) (member : chunk ∈ parts) (two : 2 ≤ chunk.length) : chunk.length < rows.length := walk.child_smaller member two
    have trueChildren := foldSound finish valid
    clear finish valid walk
    induction segments with
    | nil => simp
    | @cons part parts first rest seg ss restIH =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · cases seg with
        | leaf r signed => simpa using signed
        | child c o two opened =>
          have good := trueChildren o (by simp)
          have short := proper c.publicData.signers.toList hp two
          exact ih c.publicData.signers.toList short o.inherited (openSound c o opened good) good.1
      · apply restIH
        · intro part hp htwo
          exact proper part (by simp [hp]) htwo
        · intro c hc
          exact trueChildren c (by simp [hc])
        · exact hp

end RCSModel.Recursive
