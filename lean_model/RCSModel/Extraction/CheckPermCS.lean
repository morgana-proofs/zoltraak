module

import RCSModel.Extraction.Pins
import RCSModel.Extraction.NativeAgreement
import RCSModel.XMSS.ProgramCertificate
import RCSModel.Recursive.ComponentsRanges
import RCSModel.Recursive.ComponentsAdditions
import RCSModel.Recursive.ComponentsReceivers
import RCSModel.Recursive.ComponentsCalls
import RCSModel.Recursive.ComponentsCallers
import RCSModel.Recursive.ComponentsROM
import RCSModel.Recursive.ComponentsIntakeDescriptions
import RCSModel.Recursive.ComponentsIntakeBuses
import RCSModel.Recursive.ComponentsHeaderRows
import RCSModel.Recursive.ComponentsHeaderCursors
import RCSModel.Recursive.ComponentsHeaderBlock
import RCSModel.Recursive.ComponentsHeaderSeed
import RCSModel.Recursive.ComponentsFoldVerifier
import RCSModel.Recursive.ComponentsFoldChild
import RCSModel.Recursive.ComponentsFoldRecord

open RCSModel.Extraction.PermCS
open LeanVM.Parameters LeanVM.Protocol

private def report (path : String) (checked : CheckedProgram) : IO Unit := do
  let program := checked.toConcrete
  let (bitRows, fieldRows) := checked.data.components.foldl (fun (bits, fields) component =>
    match component with
    | .keccak => (bits, fields)
    | .r1cs c => (bits + c.boolean.size, fields + c.native.size)) (0, 0)
  IO.println s!"{path}: {program.n_components.val} components, {bitRows} Boolean rows, {fieldRows} native rows"

private def parseWord (text : String) : Except String UInt64 := do
  let some n := text.toNat? | throw "digest words must be decimal integers"
  unless n < 2^64 do throw "digest word exceeds 64 bits"
  return n.toUInt64

private def fixture : String := r#"{"version":1,"sourceVersion":14,"entry":0,"nativeVerifier":{"programId":[0,0,0,0],"tensorDimension":5},"config":{"logMaxWitnessBits":6,"logMaxTargetRows":2,"busWords":3,"logMaxInstancesPerComponent":24,"logMaxComponents":0},"components":[{"kind":"r1cs","witnessWords":1,"bitWords":1,"boolean":[[{"constant":false,"terms":[0]},{"constant":true,"terms":[]},{"constant":false,"terms":[0]}]],"native":[],"sends":[],"receives":[[{"constant":0},{"constant":0},{"witness":0}]]}]}"#

private def selfTest : IO Unit := do
  unless (decode fixture).isOk do throw (IO.userError "valid fixture rejected")
  unless (decode (fixture.replace "\"terms\":[0]" "\"terms\":[64]")).isOk == false do
    throw (IO.userError "out-of-range Boolean column accepted")
  unless (decode (fixture.replace "\"witness\":0" "\"witness\":1")).isOk == false do
    throw (IO.userError "out-of-range port column accepted")
  let native : NativeForm := { terms := #[(64, (23, 17))] }
  unless native.linear 1 70 = coefficient (23, 17) * basis 6 do
    throw (IO.userError "native suffix word failed bit lifting")
  let shared : NativeForm := { terms := #[(3, (23, 17))] }
  unless shared.linear 1 3 = coefficient (23, 17) ∧ shared.linear 1 67 = 0 do
    throw (IO.userError "Boolean-prefix field operand failed lifting")
  let word := PortWord.affine #[{ constant := true, terms := #[3, 3, 8] }, { terms := #[8] }]
  unless word.linear 3 = 0 ∧ word.linear 8 = RCSModel.R1CSKeccakPermCS.word_to_F128 3 ∧
      word.affineConstant = 1 do
    throw (IO.userError "affine port XOR or constant failed")
  let digest := artifactDigest fixture
  unless (loadPinned fixture digest).isOk do throw (IO.userError "pinned fixture rejected")
  unless (loadPinned (fixture ++ " ") digest).isOk == false do
    throw (IO.userError "changed encoded bytes accepted under the old pin")
  let source ← match decode (fixture.replace "\"tensorDimension\":5" "\"tensorDimension\":12") with
    | .ok source => pure source
    | .error reason => throw (IO.userError reason)
  let base : RCSModel.Standalone.Key := {
    programId := #v[0,0,0,0], inputBits := 6, outputBits := 2, componentBits := 0,
    tupleWords := 3, slotBits := 0, entry := 0, maxInstanceBits := 24, rmfe := true,
    components := [⟨.bit,none,false,0,1⟩], entries := [] }
  let key := { base with entries := NativeAgreement.entries source base }
  unless (NativeAgreement.certify source key).isOk do
    throw (IO.userError "independently compiled native rows rejected")
  unless (NativeAgreement.certify source {key with entries := key.entries.drop 1}).isOk == false do
    throw (IO.userError "native sparse omission accepted")
  IO.println "PermCS parser, bounds, basis lifting, affine ports and exact-byte pin checks passed"

/-- Check generated descriptions without embedding large artifacts in Lean source. -/
public def main (args : List String) : IO UInt32 := do
  match args with
  | ["--self-test"] => selfTest; return 0
  | ["--xmss-key", path, nativePath] | ["--aggregate-key", path, nativePath] =>
    let pin := if args.head! = "--xmss-key" then xmssPin else aggregatePin
    match loadApplication (← IO.FS.readFile path) pin with
    | .error reason => IO.eprintln reason; return 1
    | .ok application =>
      match NativeAgreement.loadNative application.binding.parsed (← IO.FS.readFile nativePath) with
      | .error reason => IO.eprintln reason; return 1
      | .ok native =>
        IO.println s!"{nativePath}: recomputed native program ID, dimensions, layouts and all {native.key.entries.length} sparse entries agree"
        return 0
  | ["--xmss", path] | ["--aggregate", path] =>
    let pin := if args.head! = "--xmss" then xmssPin else aggregatePin
    match loadApplication (← IO.FS.readFile path) pin with
    | .error reason => IO.eprintln s!"{path}: {reason}"; return 1
    | .ok application =>
      if args.head! = "--xmss" then
        match RCSModel.XMSS.Production.checkSoundnessCertificate application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "XMSS soundness certificate checked against the exported matrices and message ports"
      else
        match RCSModel.Recursive.Components.certifyComponents application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "Recursive root/single/done/child/base descriptors checked"
        match RCSModel.Recursive.Components.certifyAdditions with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "Recursive arithmetic rows and no-overflow ranges checked"
        match RCSModel.Recursive.Components.certifyReceivers application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "All recursive cursor/output/child/ROM receiver tags confined"
        match RCSModel.Recursive.Components.certifyCalls application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "Root and XMSS call receipts confined to their actual component IDs"
        match RCSModel.Recursive.Components.certifyCallers application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "All native transcript-helper callers classified"
        match RCSModel.Recursive.Components.certifyMaskInputs application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "All native masked-event tag, disabled-scalar, header and input rows checked"
        match RCSModel.Recursive.Components.checkProgramRomPolicy application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "All signer-ROM sender tags confined"
        match RCSModel.Recursive.Components.certifyIntake application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "Child intake start/row layouts and rebasing carry rows checked"
        match RCSModel.Recursive.Components.certifyIntakeBuses application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "Child intake control and public-data bus senders/receivers confined"
        match RCSModel.Recursive.Components.certifyHeaderCursors application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "Child-header row boundary, nine word ports and canonical cursor equations checked"
        match RCSModel.Recursive.Components.certifyHeaderBlock application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "Child-header Keccak block and all 17 serialization word inputs checked"
        match RCSModel.Recursive.Components.certifyHeaderRoot application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "Child-header root HASH initialization and terminal digest forwarding checked"
        match RCSModel.Recursive.Components.certifyHeaderSeed application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "Child-public and digest receipt confinement and transcript seed lanes checked"
        match RCSModel.Recursive.Components.certifyFoldVerifier application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok fold =>
          match RCSModel.Recursive.Components.certifyFoldSeed fold.root with
          | .error reason => IO.eprintln reason; return 1
          | .ok _ => IO.println "Fold transcript seed, all 43 joint-sumcheck rounds, terminal weights and both public matrix points checked"
        match RCSModel.Recursive.Components.certifyFoldChild application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "Fold child index increment, cursor routing and all 15 ordered record calls checked"
        match RCSModel.Recursive.Components.certifyFoldRecord application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "Fold record request, digest link, transcript squeeze, weighted target and both terminal weight updates checked"
        match RCSModel.XMSS.Production.certifyDispatch application.binding.parsed with
        | .error reason => IO.eprintln reason; return 1
        | .ok _ => IO.println "Aggregate singleton XMSS dispatcher checked"
      report path application.binding.parsed
      return 0
  | ["--pin", path, a, b, c, d] =>
    let words : Except String Digest256 := do
      return #v[← parseWord a, ← parseWord b, ← parseWord c, ← parseWord d]
    match words with
    | .error reason => IO.eprintln reason; return 1
    | .ok digest =>
      match loadPinned (← IO.FS.readFile path) digest with
      | .error reason => IO.eprintln s!"{path}: {reason}"; return 1
      | .ok program => report path program.parsed; return 0
  | [] =>
    IO.eprintln "usage: check-permcs [--self-test | --xmss file | --aggregate file | --xmss-key source key | --aggregate-key source key | --pin file w0 w1 w2 w3 | file ...]"
    return 1
  | paths =>
    let mut failed := false
    for path in paths do
      match decode (← IO.FS.readFile path) with
      | .error reason => IO.eprintln s!"{path}: {reason}"; failed := true
      | .ok checked => report path checked
    return if failed then 1 else 0
