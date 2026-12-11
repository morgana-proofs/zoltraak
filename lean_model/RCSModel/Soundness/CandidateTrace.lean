module

public import RCSModel.Soundness.CompiledTrace
public import RCSModel.Soundness.FramePorts
public import RCSModel.Soundness.KeccakReceiptSelection

/-! A packed PCS candidate determines a trace before the verifier samples
the bus fingerprint. The public counts select its live visits, including
zero visits. Its messages are the actual words of the recovered frames. -/
@[expose] public section
namespace RCSModel.Soundness.CandidateTrace

open R1CSKeccakPermCS Extraction.PermCS Extraction.PermCS.NativeAgreement
open CompiledTrace Tiling
open LeanVM.Parameters

noncomputable def instancePorts (s : Standalone.Layout) (w : Nat → UInt64)
    (cfg : ProgramConfig) (l : Standalone.Component) (id y : Nat) (raw : Extraction.PermCS.Component) :
    AbstractPermCS.Ports (Message cfg.bus_words) (localRule cfg l id raw).n_send (localRule cfg l id raw).n_receive :=
  match raw with
  | .r1cs c => FramePorts.ports c (componentFrame s c w y id)
  | .keccak => ⟨Fin.elim0,fun _ ↦ KeccakEndpoints.receipt s w id y⟩

noncomputable def trace {source : CheckedProgram} {s : Standalone.Layout} (cert : Certificate source s.key)
    (w : Nat → UInt64) : AbstractPermCS.Trace (program cert) where
  n_cmp_inst i := (s.statement.counts.getD i.val 0).toNat
  ports i y := instancePorts s w source.data.config (layoutAt cert i) i.val y.val source.data.components[i.val]

theorem count_length {source : CheckedProgram} {s : Standalone.Layout} (cert : Certificate source s.key)
    (valid : s.valid=true) : s.statement.counts.length=source.data.components.size := by
  have agree := cert.layouts
  simp only [layoutsAgree,Bool.and_eq_true,beq_iff_eq] at agree
  simp only [Standalone.Layout.valid,Bool.and_eq_true,beq_iff_eq] at valid
  exact valid.1.1.1.1.1.1.1.2.trans agree.1

theorem counts {source : CheckedProgram} {s : Standalone.Layout} (cert : Certificate source s.key)
    (valid : s.valid=true) (w : Nat → UInt64) :
    s.statement.counts.map UInt32.toNat = List.ofFn (trace cert w).n_cmp_inst := by
  have n := count_length cert valid
  apply List.ext_getElem
  · rw [List.length_map,List.length_ofFn]
    exact n
  · intro i ha hb
    have hi : i<s.statement.counts.length := by simpa using ha
    simp only [List.getElem_map,List.getElem_ofFn,trace,List.getD_eq_getElem _ _ hi]

theorem bounded {source : CheckedProgram} {s : Standalone.Layout} (cert : Certificate source s.key)
    (valid : s.valid=true) (w : Nat → UInt64) (i : Fin source.toConcrete.n_components) :
    (trace cert w).n_cmp_inst i ≤ 2^source.data.config.log_max_instances_per_component := by
  have hi : i.val < s.statement.counts.length := (count_length cert valid).symm ▸ i.isLt
  have size := cert.shape.2.2.2.2.1
  simp only [Standalone.Layout.valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at valid
  have hcount := valid.1.1.1.1.1.1.2 _ (List.getElem_mem hi)
  have dim : s.header.instanceBits.toNat ≤ s.key.maxInstanceBits := by tauto
  change (s.statement.counts.getD i.val 0).toNat ≤ _
  rw [List.getD_eq_getElem _ _ hi,←size]
  exact hcount.trans (Nat.pow_le_pow_right (by decide) dim)

def ordinaryHolds (s : Standalone.Layout) (w : Nat → UInt64) (bus id y : Nat) :
    Extraction.PermCS.Component → Prop
  | .r1cs c => let z := componentFrame s c w y id
               (c.toConcrete bus).boolean.Holds z ∧ (c.toConcrete bus).field.Holds z.toField
  | .keccak => True

theorem local_agreement {s : Standalone.Layout} (w : Nat → UInt64) (cfg : ProgramConfig)
    (l : Standalone.Component) (id y : Nat) (raw : Extraction.PermCS.Component) (valid : raw.WellFormed cfg)
    (layout : layoutAgrees raw l=true) (look : s.key.components[id]?=some l)
    (bus : s.key.tupleWords=cfg.bus_words) (live : y<(s.statement.counts.getD id 0).toNat)
    (ordinary : ordinaryHolds s w cfg.bus_words id y raw) (exceptional : KeccakOutput.allReceipts s w) :
    (localRule cfg l id raw).relation (instancePorts s w cfg l id y raw) := by
  cases raw with
  | r1cs c =>
    exact (visit_iff c valid l layout id _).mpr (FramePorts.relation c _ ordinary.1 ordinary.2)
  | keccak =>
    have flag : l.keccak=true := by
      simp only [layoutAgrees,Bool.and_eq_true] at layout
      exact layout.1.1.1.1
    have receipts := exceptional id l look flag (bus.symm ▸ valid.1) y live
    have transfer (n : Nat) (same : s.key.tupleWords=n) (fits : 52≤n) :
        (keccakComponent id.toUInt64 fits).relation ⟨Fin.elim0,fun _ ↦ KeccakEndpoints.receipt s w id y⟩ := by
      subst n
      exact receipts
    exact (KeccakPermutation.receipt_iff id.toUInt64 valid.1 _).mp (transfer _ bus valid.1)

theorem localChecks {source : CheckedProgram} {s : Standalone.Layout} (cert : Certificate source s.key)
    (w : Nat → UInt64) (ordinary : ∀ (i : Fin source.toConcrete.n_components) (y : Fin ((trace cert w).n_cmp_inst i)), ordinaryHolds s w source.data.config.bus_words i.val y.val
      source.data.components[i.val]) (exceptional : KeccakOutput.allReceipts s w) :
    ∀ i y, (program cert i).relation ((trace cert w).ports i y) := by
  intro i y
  have hi : i.val < s.key.components.length := by
    have h := cert.layouts
    simp only [layoutsAgree,Bool.and_eq_true,beq_iff_eq] at h
    exact h.1.symm ▸ i.isLt
  exact local_agreement w _ _ i y _ (source.valid.2.2.2.2.2.2 i) (layoutAt_agrees cert i)
    (List.getElem?_eq_getElem hi) cert.shape.2.1 y.isLt (ordinary i y) exceptional

end RCSModel.Soundness.CandidateTrace
end
