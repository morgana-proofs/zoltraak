module

public import RCSModel.Soundness.CandidateTrace
public import RCSModel.Soundness.ComponentGrid
public import RCSModel.Soundness.KeccakReceiptChannel

/-! Bus soundness on the concrete trace reconstructed from a PCS candidate.
Messages are fixed before sampling the common challenge vector. -/
@[expose] public section
namespace RCSModel.Soundness.CandidateTrace

open R1CSKeccakPermCS Extraction.PermCS Extraction.PermCS.NativeAgreement
open CompiledTrace Tiling LeanVM.Parameters OracleComp
open scoped ENNReal

def castTrace {M : Type} {n : Nat} {P Q : AbstractPermCS.Program M n} (eq : P=Q)
    (tr : AbstractPermCS.Trace P) : AbstractPermCS.Trace Q := eq ▸ tr

theorem cast_count {M : Type} {n : Nat} {P Q : AbstractPermCS.Program M n} (eq : P=Q)
    (tr : AbstractPermCS.Trace P) : (castTrace eq tr).n_cmp_inst=tr.n_cmp_inst := by cases eq; rfl

theorem cast_local {M : Type} {n : Nat} {P Q : AbstractPermCS.Program M n} (eq : P=Q)
    (tr : AbstractPermCS.Trace P) (h : ∀ i y, (P i).relation (tr.ports i y)) :
    ∀ i y, (Q i).relation ((castTrace eq tr).ports i y) := by cases eq; exact h

noncomputable def concrete {source : CheckedProgram} {s : Standalone.Layout} (cert : Certificate source s.key)
    (w : Nat → UInt64) : AbstractPermCS.Trace source.toConcrete.toAbstract := castTrace (program_eq cert) (trace cert w)

/-- A nonsatisfiable statement with valid local frames can pass its bus check
on this candidate only within the multiset fingerprint collision bound. -/
theorem false_candidate_product {source : CheckedProgram} {s : Standalone.Layout} (cert : Certificate source s.key)
    (valid : s.valid=true) (w : Nat → UInt64)
    (ordinary : ∀ (i : Fin source.toConcrete.n_components) (y : Fin ((trace cert w).n_cmp_inst i)),
      ordinaryHolds s w source.data.config.bus_words i.val y.val source.data.components[i.val])
    (exceptional : KeccakOutput.allReceipts s w)
    (bad : ¬ TraceFor source.toConcrete s.key.entry s.statement s.header) :
    let tr := concrete cert w
    let b := boundary (cfg := source.data.config) s.key.entry s.statement s.header.finalTimes
    Pr{let q ← $ᵗ (Fin (source.data.config.bus_words+1) → E)}[TraceProduct s tr q] ≤
      ((max (b.publicSend+sent tr).card (b.publicReceive+received tr).card : Nat) : ℝ≥0∞) / Fintype.card E := by
  have mult : (concrete cert w).n_cmp_inst=(trace cert w).n_cmp_inst := cast_count ..
  apply false_trace_product_probability
  · intro i
    rw [mult]
    exact bounded cert valid w i
  · rw [mult]
    exact counts cert valid w
  · exact cast_local _ _ (localChecks cert w ordinary exceptional)
  · exact bad

/-- At a real exceptional visit the full universal matrix reads its one
padded receive tuple. The seven other channels vanish. -/
theorem exceptional_channel {source : CheckedProgram} {s : Standalone.Layout} (cert : Certificate source s.key)
    (valid : s.valid=true) (key : s.key.admissible=true) (w : Nat → UInt64)
    (ch : Fin 8) (y : Fin (2^s.header.instanceBits.toNat)) (z : Fin (2^s.key.componentBits))
    (a : Fin (2^s.key.outputBits)) (t : Fin (2^s.key.slotBits)) (gamma : List E)
    (live : y.val < (s.statement.counts.getD z.val 0).toNat) (kind : source.data.components[z.val]?=some .keccak)
    {l : Standalone.Component} {n : UInt32} (active : KeccakOutput.Active s z.val l n) :
    MatrixAction.channelValue s w (ScheduledChannels.rows (Accumulator.TensorSemantics.booleanPoint s.header.instanceBits.toNat y)
      (Accumulator.TensorSemantics.booleanPoint s.key.componentBits z) (Accumulator.TensorSemantics.booleanPoint s.key.outputBits a)
      (Accumulator.TensorSemantics.booleanPoint s.key.slotBits t) gamma []) ch =
      if ch.val=7 ∧ t.val=0 then ∑ j : Fin s.key.tupleWords,
        gamma.getD j.val 0 * word_to_F128 (KeccakEndpoints.receipt s w z y j) else 0 := by
  rw [GateCube.component_channel cert valid key w ch y z a t gamma live .keccak kind]
  simpa only [GateCube.ordinaryBlock,GateCube.receiptBlock,List.map_nil,List.sum_nil,zero_add,eq_self,true_and]
    using KeccakEndpoints.receipt_channel valid key w active y z ch a t gamma

end RCSModel.Soundness.CandidateTrace
end
