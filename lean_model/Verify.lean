import RCSModel.Verifier.Json

/-! Run the extracted verifier on raw Rust execution proofs. Each proof gets a fresh
transcript. Exit 0 if all verify, 1 for a rejection, 2 for usage or malformed JSON. -/
def main (args : List String) : IO UInt32 := do
  let path :: proofs@(_ :: _) := args | do
    IO.eprintln "usage: verify-extracted ARTIFACT.json PROOF.bin ..."
    return 2
  let text ← IO.FS.readFile path
  match RCSModel.Verifier.ExtractedVerifier.decode text with
  | .error reason =>
    IO.eprintln s!"{path}: {reason}"
    return 2
  | .ok verifier =>
    let mut all := true
    for proof in proofs do
      let bytes ← IO.FS.readBinFile proof
      let ok := verifier.verify bytes.data.toList
      IO.println s!"{if ok then "accepted" else "rejected"} {proof}"
      all := all && ok
    return if all then 0 else 1
