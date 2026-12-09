module

public import Lean.Data.Json.FromToJson.Basic
public import Lean.Data.Json.Parser
public import RCSModel.Verifier.Program

/-! Reader for artifacts emitted by `Verifier::extract`. Digest words are unsigned
64-bit JSON integers in little-endian lane order. -/

@[expose] public section
namespace RCSModel.Verifier

open Lean
deriving instance FromJson for Instruction

def decodeDigest (v : Json) : Except String LeanVM.Protocol.Digest256 := do
  let words : Array Nat ← fromJson? v
  if h : words.size = 4 then
    unless words.all (· < 2^64) do throw "digest word exceeds 64 bits"
    return (Vector.mk words h).map Nat.toUInt64
  else throw "digest must contain four words"

instance : FromJson ExtractedVerifier where
  fromJson? v := do
    return {
      version := ← v.getObjValAs? Nat "version"
      programId := ← decodeDigest (← v.getObjVal? "programId")
      publicDigest := ← decodeDigest (← v.getObjVal? "publicDigest")
      instructions := ← v.getObjValAs? (List Instruction) "instructions"
    }

/-- Decode an exported artifact, including one embedded in Lean with `include_str`. -/
def ExtractedVerifier.decode (text : String) : Except String ExtractedVerifier :=
  (Json.parse text).bind fromJson?

end RCSModel.Verifier
end
