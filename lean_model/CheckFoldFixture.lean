import RCSModel.Standalone.Json
import RCSModel.Recursive.Partition

/-! Cross-language check against the ordered scalars emitted by Rust's fold fixture. -/
open RCSModel RCSModel.Standalone RCSModel.Accumulator
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

def readFields : Nat → Proof → Option (List E)
  | 0, bytes => if bytes.isEmpty then some [] else none
  | n+1, bytes => do
    let (x,bytes) ← takeScalar bytes
    return x :: (← readFields n bytes)

def main (args : List String) : IO UInt32 := do
  let [root] := args | return 2
  let dir : System.FilePath := root
  let readBin := fun path ↦ do return (← IO.FS.readBinFile (dir / path)).data.toList
  let k ← IO.ofExcept (decodeKey (← IO.FS.readFile (dir/"program.json")))
  let s ← IO.ofExcept ((Lean.Json.parse (← IO.FS.readFile (dir/"statement.json"))).bind decodeStatement)
  let h ← IO.ofExcept ((Lean.Json.parse (← IO.FS.readFile (dir/"header.json"))).bind decodeHeader)
  let some advice := readFields 12 (← readBin "fold-advice") | return 1
  let some o := deferWith (m := Id) keccakF1600 ⟨k,s,h⟩ (← readBin "accept-known-answer.bin") advice | return 1
  let base : FoldChild := ⟨Recursive.neutral k,o.tensor,o.keccak⟩
  let mut parent := base
  for i in List.range 2 do
    let proof ← readBin s!"fold-proof-{i}"
    let children := [parent,base]
    let some pair := runFoldWith (m := Id) keccakF1600 k.toShape children proof | return 1
    let fields := pair.tensor.point ++ [pair.tensor.value] ++ pair.keccakPoint ++ [pair.keccakValue]
    let expected ← readBin s!"fold-result-{i}"
    unless pair.tensor.programId == k.programId && fields.flatMap E.toBytes == expected do return 1
    if (runFoldWith (m := Id) keccakF1600 k.toShape children (proof ++ [0])).isSome then return 1
    parent := {base with inherited := pair}
  IO.println "Both two-child folds match Rust, including the inherited matrix pair."
  return 0
