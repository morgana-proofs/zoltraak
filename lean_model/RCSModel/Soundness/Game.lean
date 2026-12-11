module

public import Statement.RandomPermutation
public import RCSModel.Standalone.Execution
public import RCSModel.R1CSKeccakPermCS

/-! The execution soundness experiment, sharing one oracle between the adaptive prover, header
hash, transcript and Merkle openings. The oracle implementation and query-cost convention are pinned
LeanVM/VCVio definitions. A numerical bound on this game requires the IOP and sponge reductions. -/

@[expose] public section

namespace RCSModel.Soundness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open RCSModel.R1CSKeccakPermCS
open OracleComp OracleSpec

def paddedMessage (width : Nat) (tag address : UInt64) (cell : List UInt64) : Message width :=
  fun i ↦ (tag :: address :: cell).getD i.val 0

/-- External entry, RAM and read-once messages in the actual proof's public boundary. -/
def boundary {cfg : ProgramConfig} (entry : Nat) (s : Standalone.Statement)
    (finalTimes : List UInt32) : Statement cfg :=
  let send := paddedMessage cfg.bus_words
  let ram := s.initialRam.zipIdx
  { publicSend := ((send 0 entry.toUInt64 s.publicInput) ::
      (ram.map fun (m,i) ↦ send 1 i.toUInt64 m) ++
      s.readOnce.zipIdx.map (fun (m,i) ↦ send 2 i.toUInt64 m) : List _)
    publicReceive := (ram.map fun (_,i) ↦
      send 1 (i + (finalTimes.getD i 0).toNat * 2^32).toUInt64 (s.finalRam.getD i [])) }

/-- Holds when an actual single-frame PermCS trace has the advertised public boundary and visit
counts. Forgetting the counts and final times gives acceptance of the user-visible statement. -/
def TraceFor {cfg : ProgramConfig} (p : Program cfg) (entry : Nat) (st : Standalone.Statement)
    (h : Standalone.Header) : Prop :=
  ∃ tr : AbstractPermCS.Trace p.toAbstract,
    (∀ i, tr.n_cmp_inst i ≤ 2^cfg.log_max_instances_per_component) ∧
    st.counts.map UInt32.toNat = List.ofFn tr.n_cmp_inst ∧
    AbstractPermCS.Satisfies p.toAbstract (boundary entry st h.finalTimes) tr

theorem TraceFor.accepts {cfg : ProgramConfig} {p : Program cfg} {entry st h}
    (hw : TraceFor p entry st h) : p.Accepts (boundary entry st h.finalTimes) := by
  obtain ⟨tr,cap,_,relation⟩ := hw
  exact ⟨tr,cap,relation⟩

structure Attempt where
  statement : Standalone.Statement
  header : Standalone.Header
  proof : Proof

/-- The fixed key is provided before the prover chooses any of the three byte-level inputs. -/
noncomputable def executionGame {cfg : ProgramConfig} (p : Program cfg) (k : Standalone.Key)
    (adversary : OracleComp Common.RandomPermutationOracles Attempt) :
    OracleComp Common.RandomPermutationOracles Bool := by
  classical
  exact do
    let a ← adversary
    let accept ← Standalone.verifyWith Common.queryPermutation ⟨k,a.statement,a.header⟩ a.proof
    return accept && decide (¬TraceFor p k.entry a.statement a.header)

noncomputable def executionAdvantage {cfg : ProgramConfig} (p : Program cfg) (k : Standalone.Key)
    (adversary : OracleComp Common.RandomPermutationOracles Attempt) :=
  Pr{let b ← Common.runWithRandomPermutation (executionGame p k adversary)}[b = true]

end RCSModel.Soundness
