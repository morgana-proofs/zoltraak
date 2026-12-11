module

public import RCSModel.Accumulator.Protocol
public import Statement.Verifier.Whir

/-! The runtime layout admitted by the tiled verifier. Coordinates are low bit first.
The tile map is additive, including on overlapping admissible patches. -/

@[expose] public section

namespace RCSModel.Standalone

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open RCSModel.Accumulator (eqIndex)

inductive View where | word | bit deriving DecidableEq, Inhabited

structure Component where
  view : View
  booleanWords : Option Nat
  keccak : Bool
  sendSlots : Nat
  receiveSlots : Nat
  deriving Inhabited

def Component.viewAt (c : Component) (i : Nat) : View :=
  match c.booleanWords with
  | none => c.view
  | some p => if i < 64*p then .bit else .word

structure Entry where
  channel : Fin 8
  row : Nat
  column : Option Nat
  component : Nat
  coefficient : E

structure Key extends Accumulator.Shape where
  entry : Nat
  components : List Component
  entries : List Entry
  maxInstanceBits : Nat
  rmfe : Bool

def Key.componentAdmissible (k : Key) (c : Component) : Bool :=
    (c.sendSlots ≤ 2^k.slotBits && c.receiveSlots ≤ 2^k.slotBits &&
     (c.booleanWords.all (fun w ↦ !c.keccak && c.view == .bit && 64*w ≤ 2^k.inputBits))) &&
    (!c.keccak || c.view == .bit && 13 ≤ k.inputBits && c.sendSlots == 0 && c.receiveSlots == 1 &&
      52 ≤ k.tupleWords)
def Key.entryAdmissible (k : Key) (e : Entry) : Bool := Id.run do
    let some c := k.components[e.component]? | return false
    let i := e.channel.val
    let stride := 2^(log2Ceil k.tupleWords)
    return !c.keccak && e.row < 2^k.outputBits && e.column.all (· < 2^k.inputBits) &&
      (if i < 3 then c.view == .word || c.booleanWords.isSome
       else if i < 6 then c.view == .bit && e.column.all (fun j ↦ c.viewAt j == .bit) &&
         (e.coefficient == 0 || e.coefficient == 1)
       else e.row%stride < k.tupleWords && e.row/stride < (if i == 6 then c.sendSlots else c.receiveSlots))
def Key.admissible (k : Key) : Bool :=
  k.components.length ≤ 2^k.componentBits &&
    k.inputBits ≤ 32 && k.outputBits ≤ 32 && k.componentBits ≤ 32 && k.maxInstanceBits ≤ 32 &&
    k.entry < k.components.length && 2 ≤ k.tupleWords &&
    k.slotBits+log2Ceil k.tupleWords ≤ k.outputBits && k.components.all k.componentAdmissible &&
    (k.components.filter (·.keccak)).length ≤ 1 && k.entries.all k.entryAdmissible

structure Statement where
  counts : List UInt32
  publicInput : List UInt64
  initialRam : List (List UInt64)
  finalRam : List (List UInt64)
  readOnce : List (List UInt64)
  logInvRate : UInt32

structure Tile where
  view : View
  component : UInt32
  instanceBits : UInt8
  localBits : UInt8
  localOffset : UInt64
  sourceOffset : UInt64

structure Header where
  wordBits : UInt8
  instanceBits : UInt8
  tiles : List Tile
  finalTimes : List UInt32

structure Layout where
  key : Key
  statement : Statement
  header : Header

def Layout.stack (s : Layout) := max 16 s.header.wordBits.toNat

def lengthWords (xs : List UInt64) := xs.length.toUInt64 :: xs

def Statement.words (s : Statement) : List UInt64 :=
  let counts := (s.counts.reverse.dropWhile (· == 0)).reverse
  lengthWords (counts.map UInt32.toUInt64) ++ lengthWords s.publicInput ++
    ([s.initialRam,s.finalRam,s.readOnce].flatMap fun m ↦
      m.length.toUInt64 :: m.flatMap lengthWords) ++ [s.logInvRate.toUInt64]

/-- Byte string hashed alongside the program identifier when seeding Fiat–Shamir. -/
def Layout.bytes (s : Layout) : List UInt8 :=
  let le := KeccakHash.wordBytes
  let u32 := fun (w : UInt32) ↦ (le w.toUInt64).take 4
  "RCSST014".toUTF8.data.toList ++ s.statement.words.flatMap le ++
    "Morglir/tiled-RCS/0.2/keccak-12-12/bit-tiling/header".toUTF8.data.toList ++
    [0, s.header.wordBits, s.header.instanceBits] ++ le s.header.tiles.length.toUInt64 ++
    (s.header.tiles.flatMap fun t ↦ [if t.view == .bit then 1 else 0] ++ u32 t.component ++
      [t.instanceBits,t.localBits] ++ le t.localOffset ++ le t.sourceOffset) ++
    le s.header.finalTimes.length.toUInt64 ++ s.header.finalTimes.flatMap u32

def aligned (width free start : Nat) : Bool :=
  free ≤ width && start < 2^width && start % 2^free == 0

def Tile.valid (t : Tile) (s : Layout) : Bool := Id.run do
  let some c := s.key.components[t.component.toNat]? | return false
  let a := t.localBits.toNat
  let b := t.instanceBits.toNat
  let i := t.localOffset.toNat
  let n := (s.statement.counts.getD t.component.toNat 0).toNat
  return aligned s.key.inputBits a i && c.viewAt i == t.view && c.viewAt (i+2^a-1) == t.view &&
    b ≤ s.header.instanceBits.toNat && n.testBit b &&
    (!c.keccak || [0,2048,4096].any (fun start ↦ start ≤ i && i+2^a ≤ start+1600)) &&
    aligned (s.header.wordBits.toNat + if t.view == .bit then 6 else 0) (a+b) t.sourceOffset.toNat

def Layout.valid (s : Layout) : Bool :=
  let p := s.statement
  let y := s.header.instanceBits.toNat
  y ≤ s.key.maxInstanceBits && (!s.key.rmfe || 4 ≤ y) &&
    (Whir.ladder s.stack p.logInvRate.toNat).isSome &&
    p.counts.length == s.key.components.length && p.counts.all (fun n ↦ n.toNat ≤ 2^y) &&
    p.initialRam.length == s.header.finalTimes.length &&
    (p.finalRam.isEmpty || p.initialRam.map List.length == p.finalRam.map List.length) &&
    p.initialRam.length < 2^32 && p.readOnce.length < 2^32 &&
    (p.publicInput :: (p.initialRam ++ p.readOnce)).all (fun m ↦ m.length+2 ≤ s.key.tupleWords) &&
    s.header.tiles.all (·.valid s)

structure LocalPoint where
  a : List E
  y : List E
  z : List E

def LocalPoint.split (p : List E) (a y : Nat) : LocalPoint :=
  ⟨p.take a, (p.drop a).take y, p.drop (a+y)⟩

def liveWeight (p : List E) (count : Nat) : E := 1 + paddingWeight p count

def Layout.support (s : Layout) (y z : List E) : E :=
  sumE (s.statement.counts.zipIdx.map fun (n,c) ↦ eqIndex z c * liveWeight y n.toNat)

def Layout.activeSlots (s : Layout) (slot y z : List E) (right : Bool) : E :=
  sumE ((s.key.components.zip s.statement.counts).zipIdx.map fun ((c,n),i) ↦
    eqIndex z i * liveWeight y n.toNat * liveWeight slot (if right then c.receiveSlots else c.sendSlots))

def suffix (p : List E) (free offset : Nat) : E := eqIndex (p.drop free) (offset >>> free)

def Tile.weight (t : Tile) (s : Layout) (p : LocalPoint) (source : List E) : E :=
  let a := t.localBits.toNat
  let b := t.instanceBits.toNat
  let c := t.component.toNat
  let n := (s.statement.counts.getD c 0).toNat
  let first := (n >>> (b+1)) <<< (b+1)
  eqIndex p.z c * suffix p.a a t.localOffset.toNat * suffix p.y b first *
    suffix source (a+b) t.sourceOffset.toNat * eqEval (p.y.take b) (source.take b) *
    eqEval (p.a.take a) ((source.drop b).take a)

def Layout.initial (s : Layout) (v : View) (p : LocalPoint) (source : List E) : E :=
  sumE ((s.header.tiles.filter (fun t ↦ t.view == v)).map (fun t ↦ t.weight s p source))

end RCSModel.Standalone
