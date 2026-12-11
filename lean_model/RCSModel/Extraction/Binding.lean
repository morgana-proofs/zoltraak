module

public import RCSModel.Extraction.PermCS
public import Statement.Keccak

/-! An extracted matrix program can be selected by its exact encoded bytes and
a pinned Keccak digest. The artifact digest and the native Fiat–Shamir program
identifier are distinct values carried explicitly by this interface. -/

@[expose] public section
namespace RCSModel.Extraction.PermCS

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash

def artifactDigest (text : String) : Digest256 := keccak256 text.toUTF8.data.toList

structure BoundProgram (text : String) (pinned : Digest256) where
  parsed : CheckedProgram
  decoded : decode text = .ok parsed
  digest_matches : artifactDigest text = pinned

/-- Select the concrete program only after both decoding and digest checks succeed. -/
def loadPinned (text : String) (pinned : Digest256) : Except String (BoundProgram text pinned) :=
  match decoded : decode text with
  | .error reason => .error reason
  | .ok parsed =>
    if equal : artifactDigest text = pinned then .ok ⟨parsed, decoded, equal⟩
    else .error "extracted program digest mismatch"

def BoundProgram.program {text pinned} (p : BoundProgram text pinned) := p.parsed.toConcrete

theorem BoundProgram.accepts_toAbstract {text pinned} (p : BoundProgram text pinned)
    (statement : RCSModel.R1CSKeccakPermCS.Statement p.parsed.data.config)
    (accepted : p.program.Accepts statement) :
    RCSModel.AbstractPermCS.Accepts p.program.toAbstract statement :=
  RCSModel.R1CSKeccakPermCS.Program.Accepts.toAbstract accepted

end RCSModel.Extraction.PermCS
