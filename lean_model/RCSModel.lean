module

public import ArkLib.Data.MvPolynomial.Multilinear
public import ArkLib.ProofSystem.ConstraintSystem.MemoryChecking
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Multiset.Basic
public import RCSModel.AbstractPermCS
public import RCSModel.R1CSKeccakPermCS
public import RCSModel.Verifier.Program

/-!
# RCS models

* `RCSModel.AbstractPermCS` defines local relations, traces and public message balance.
* `RCSModel.R1CSKeccakPermCS` defines programs with R1CS and Keccak components.
  Its `Program.Accepts` is the relation for the planned Rust verifier correspondence theorem.
  `Program.toAbstract` gives the interpretation in the abstract model.
* `RCSModel.Verifier.Program` gives the extracted execution decision.
  `ExtractedVerifier.program` builds the LeanVM verifier program and
  `ExtractedVerifier.verify` runs it on a byte string with Keccak-f[1600].
-/
