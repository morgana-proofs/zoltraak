module

public import RCSModel.Accumulator.NativeRom

/-! The deferred output decision in the ROM theorem is the actual prepared-key
matrix decision. Equality uses the returned claim dimensions, derived from the
fold program, rather than assuming arbitrary list evaluations coincide. -/
@[expose] public section
namespace RCSModel.VerifierProgramLogic

open LeanVM.Protocol.Compile

theorem bind_congr_possible {α β : Type} (program : VerifierProgram α)
    (left right : α → VerifierProgram β)
    (same : ∀ a, PossibleReturn program a → left a = right a) :
    program.bind left = program.bind right := by
  induction program with
  | ret a => exact same a (.ret a)
  | fail => rfl
  | read k ih =>
    simp only [VerifierProgram.bind]
    congr 1
    funext x
    exact ih x (fun a possible => same a (.read x possible))
  | sample k ih =>
    simp only [VerifierProgram.bind]
    congr 1
    funext x
    exact ih x (fun a possible => same a (.sample x possible))
  | grind bits next ih =>
    simp only [VerifierProgram.bind]
    exact congrArg (VerifierProgram.grind bits) (ih (fun a possible => same a (.grind bits possible)))
  | commit height width row next ih =>
    simp only [VerifierProgram.bind]
    exact congrArg (VerifierProgram.commit height width row)
      (ih (fun a possible => same a (.commit height width row possible)))
  | query index positions k ih =>
    simp only [VerifierProgram.bind]
    congr 1
    funext leaves
    exact ih leaves (fun a possible => same a (.query index positions leaves possible))

end RCSModel.VerifierProgramLogic

namespace RCSModel.Accumulator.NativeRom

open LeanVM.Parameters LeanVM.Protocol.Compile TensorSemantics RCSModel.VerifierProgramLogic

noncomputable def keyDecisionProgram (key : Standalone.Key) (children : List FoldChild) : VerifierProgram Bool := by
  classical
  exact foldProgram key.toShape children >>= fun pair => .ret (decide (Oracle.PairValid key pair))

theorem keyDecisionProgram_eq (key : Standalone.Key) (valid : key.admissible = true) (children : List FoldChild) :
    keyDecisionProgram key children =
      RomSpec.decisionProgram key.toShape children (programEntries key) RCSModel.Soundness.KeccakMatrix.entries := by
  unfold keyDecisionProgram RomSpec.decisionProgram
  apply bind_congr_possible
  intro pair possible
  obtain ⟨_,⟨trace⟩⟩ := foldProgram_possible_trace key.toShape children pair possible
  obtain ⟨tensor_length,keccak_length⟩ := trace.output_dimensions
  have tensor := admissible_matrix key valid pair.tensor.point tensor_length
  have keccak := keccak_evaluate pair.keccakPoint keccak_length
  apply congrArg VerifierProgram.ret
  apply decide_eq_decide.mpr
  simp only [Oracle.PairValid,RomSpec.pairValid,tensor,keccak]

noncomputable def keyVerifier (key : Standalone.Key) (z : PublicPrefix.Children key.toShape × Proof) :
    OracleComp LeanVM.Protocol.Compile.Rom.KeccakCalls Bool :=
  LeanVM.Protocol.Compile.Rom.verifierComp (FoldSeed.native key.toShape z.1.val)
    (keyDecisionProgram key z.1.val) z.2

theorem keyVerifier_eq (key : Standalone.Key) (valid : key.admissible = true)
    (z : PublicPrefix.Children key.toShape × Proof) :
    keyVerifier key z = verifier key.toShape (programEntries key) RCSModel.Soundness.KeccakMatrix.entries z := by
  unfold keyVerifier verifier
  rw [keyDecisionProgram_eq key valid]

end RCSModel.Accumulator.NativeRom
end
