import RCSModel.Standalone.Json

open RCSModel.Standalone

def main (args : List String) : IO UInt32 := do
  let key :: st :: hdr :: proofs@(_ :: _) := args | do
    IO.eprintln "usage: verify-tiled PROGRAM.json STATEMENT.json HEADER.json PROOF.bin ..."
    return 2
  let key ← IO.ofExcept (decodeKey (← IO.FS.readFile key))
  let st ← IO.ofExcept ((Lean.Json.parse (← IO.FS.readFile st)).bind decodeStatement)
  let hdr ← IO.ofExcept ((Lean.Json.parse (← IO.FS.readFile hdr)).bind decodeHeader)
  let mut valid := true
  for file in proofs do
    let ok := verify ⟨key,st,hdr⟩ (← IO.FS.readBinFile file).data.toList
    IO.println s!"{if ok then "accepted" else "rejected"} {file}"
    valid := valid && ok
  return if valid then 0 else 1
