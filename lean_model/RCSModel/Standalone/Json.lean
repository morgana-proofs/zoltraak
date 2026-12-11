module

public import Lean.Data.Json.Parser
public import Lean.Data.Json.FromToJson.Basic
public import RCSModel.Standalone.Execution

/-! Reader for the native verifier's compact program, statement and header wire descriptions.
The trusted program file is the exact byte string produced by Rust's compact JSON serializer. -/

@[expose] public section

namespace RCSModel.Standalone

open Lean LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier

abbrev Decode := Except String

def boundedNat (v : Json) (bits : Nat) : Decode Nat := do
  let n ← v.getNat?
  if n < 2^bits then return n else throw s!"integer exceeds {bits} bits"

def uint64 (v : Json) : Decode UInt64 := return (← boundedNat v 64).toUInt64

def words (v : Json) : Decode (List UInt64) := do (← v.getArr?).toList.mapM uint64

def cells (v : Json) : Decode (List (List UInt64)) := do (← v.getArr?).toList.mapM words

def decodeView (v : Json) : Decode View := do
  match ← v.getStr? with
  | "Word" => return .word
  | "Bit" => return .bit
  | _ => throw "unknown source view"

def decodeComponent (v : Json) : Decode Component := do
  let slots ← v.getObjValAs? (List Nat) "slots"
  let [l,r] := slots | throw "expected two slot counts"
  let bw ← match v.getObjVal? "boolean_words" with
    | .error _ => pure none
    | .ok j => fromJson? j
  return ⟨← decodeView (← v.getObjVal? "view"),bw,← v.getObjValAs? Bool "keccak",l,r⟩

def decodeEntry (v : Json) : Decode Entry := do
  let labels := ["A","B","C","BitA","BitB","BitC","Left","Right"]
  let n := labels.idxOf (← v.getObjValAs? String "channel")
  if h : n < 8 then
    let [a,b] ← words (← v.getObjVal? "coefficient") | throw "expected two field limbs"
    return ⟨⟨n,h⟩,← v.getObjValAs? Nat "row",← v.getObjValAs? (Option Nat) "column",
      ← v.getObjValAs? Nat "component",E.ofLimbs (K.ofLane a) (K.ofLane b)⟩
  else throw "unknown tensor channel"

def decodeKey (raw : String) : Decode Key := do
  let v ← Json.parse raw
  let cs ← (← v.getObjValAs? (List Json) "components").mapM decodeComponent
  let p ← v.getObjVal? "profile"
  let backend ← p.getObjValAs? String "boolean"
  unless ["Ordinary","Rmfe16"].contains backend do throw "unknown Boolean backend"
  let data := "Morglir/tiled-RCS/0.2/keccak-12-12/bit-tiling/pruned-whir/key".toUTF8.data.toList ++
    [0] ++ raw.toUTF8.data.toList
  let id := KeccakHash.keccak256With (m := Id) keccakF1600 data
  let k : Key := {
    programId := id, inputBits := ← v.getObjValAs? Nat "input_bits",
    outputBits := ← v.getObjValAs? Nat "output_bits", componentBits := log2Ceil cs.length,
    tupleWords := ← v.getObjValAs? Nat "tuple_words",
    slotBits := log2Ceil (cs.foldl (fun n c ↦ max n (max c.sendSlots c.receiveSlots)) 0),
    entry := ← v.getObjValAs? Nat "entry", components := cs,
    entries := ← (← v.getObjValAs? (List Json) "tensor").mapM decodeEntry,
    maxInstanceBits := ← p.getObjValAs? Nat "y_max", rmfe := backend == "Rmfe16" }
  let xp ← p.getObjValAs? Nat "x_max"
  let zp ← p.getObjValAs? Nat "z_max"
  let chunks ← p.getObjValAs? Nat "chunk_bits"
  unless 0 < xp && xp ≤ 32 && 0 < zp && zp ≤ 32 && 0 < chunks && 0 < k.maxInstanceBits &&
    max k.inputBits k.outputBits ≤ xp && k.componentBits ≤ zp && k.admissible do throw "invalid key"
  return k

def decodeStatement (v : Json) : Decode Statement := do
  let counts ← (← v.getObjValAs? (List Json) "counts").mapM (boundedNat · 32)
  return ⟨counts.map Nat.toUInt32,← words (← v.getObjVal? "public_input"),
    ← cells (← v.getObjVal? "initial_ram"),← cells (← v.getObjVal? "final_ram"),
    ← cells (← v.getObjVal? "read_once"),(← boundedNat (← v.getObjVal? "log_inv_rate") 32).toUInt32⟩

def decodeTile (v : Json) : Decode Tile := do
  let part ← v.getObjVal? "local"
  return ⟨← decodeView (← v.getObjVal? "view"),(← boundedNat (← v.getObjVal? "component") 32).toUInt32,
    (← boundedNat (← v.getObjVal? "instance_bits") 8).toUInt8,(← boundedNat (← part.getObjVal? "free_bits") 8).toUInt8,
    ← uint64 (← part.getObjVal? "offset"),← uint64 (← v.getObjVal? "source_offset")⟩

def decodeHeader (v : Json) : Decode Header := do
  return ⟨(← boundedNat (← v.getObjVal? "word_bits") 8).toUInt8,
    (← boundedNat (← v.getObjVal? "instance_bits") 8).toUInt8,
    ← (← v.getObjValAs? (List Json) "tiles").mapM decodeTile,
    (← (← v.getObjValAs? (List Json) "final_times").mapM (boundedNat · 32)).map Nat.toUInt32⟩

end RCSModel.Standalone
