module

public import RCSModel.Soundness.Boundary
public import RCSModel.Soundness.Permutation
import LeanVM.Protocol.Field

/-! The first permutation-product equality, with the verifier's exact public
boundary, detects a bad concrete locally satisfying trace at a fresh challenge. -/

@[expose] public section
namespace RCSModel.Soundness

open RCSModel.R1CSKeccakPermCS LeanVM.Parameters OracleComp
open scoped ENNReal

variable {cfg : ProgramConfig} {p : Program cfg}

def sent (t : AbstractPermCS.Trace p.toAbstract) : Multiset (Message cfg.bus_words) :=
  ∑ c, ∑ i, ∑ j, {(t.ports c i).send j}

def received (t : AbstractPermCS.Trace p.toAbstract) : Multiset (Message cfg.bus_words) :=
  ∑ c, ∑ i, ∑ j, {(t.ports c i).receive j}

def TraceProduct (l : Standalone.Layout) (t : AbstractPermCS.Trace p.toAbstract)
    (q : Fin (cfg.bus_words+1) → E) : Prop :=
  let gamma := fun i ↦ q i.succ
  let beta := q 0
  let external := l.boundary (List.ofFn gamma) beta
  ((sent t).map (wordFactor gamma beta)).prod * external.1 =
    ((received t).map (wordFactor gamma beta)).prod * external.2

/-- Soundness for the actual two public products and all internal ports.
The frame, header and count vector are fixed before the independent challenge. -/
theorem false_trace_product_probability (l : Standalone.Layout) (t : AbstractPermCS.Trace p.toAbstract)
    (cap : ∀ c, t.n_cmp_inst c ≤ 2^cfg.log_max_instances_per_component)
    (counts : l.statement.counts.map UInt32.toNat = List.ofFn t.n_cmp_inst)
    (localChecks : ∀ c i, (p.toAbstract c).relation (t.ports c i))
    (bad : ¬TraceFor p l.key.entry l.statement l.header) :
    let b := boundary (cfg := cfg) l.key.entry l.statement l.header.finalTimes
    Pr{let q ← $ᵗ (Fin (cfg.bus_words+1) → E)}[TraceProduct l t q] ≤
      ((max (b.publicSend + sent t).card (b.publicReceive + received t).card : Nat) : ℝ≥0∞) /
        Fintype.card E := by
  classical
  let b := boundary (cfg := cfg) l.key.entry l.statement l.header.finalTimes
  let left := b.publicSend + sent t
  let right := b.publicReceive + received t
  have ne : left ≠ right := fun same ↦ bad ⟨t,cap,counts,localChecks,same⟩
  have enc : left.map Bus.encode ≠ right.map Bus.encode :=
    fun eq ↦ ne (Multiset.map_injective Bus.encode_injective eq)
  have collision := Bus.mismatch_probability enc
  have products (q : Fin (cfg.bus_words+1) → E) : TraceProduct l t q ↔
      ((left.map Bus.encode).map fun m ↦ q 0 + ∑ i, m i*q i.succ).prod =
      ((right.map Bus.encode).map fun m ↦ q 0 + ∑ i, m i*q i.succ).prod := by
    simp only [TraceProduct]
    rw [boundary_products (cfg := cfg)]
    simp only [left,right,b,Multiset.map_map,Multiset.map_add,Multiset.prod_add,
      Function.comp_def, Bus.encode,wordFactor]
    rw [mul_comm ((sent t).map _).prod, mul_comm ((received t).map _).prod]
    rfl
  have event : TraceProduct l t = fun q ↦
      ((left.map Bus.encode).map fun m ↦ q 0 + ∑ i, m i*q i.succ).prod =
      ((right.map Bus.encode).map fun m ↦ q 0 + ∑ i, m i*q i.succ).prod :=
    funext fun q ↦ propext (products q)
  rw [event]
  simpa only [Multiset.card_map] using collision

end RCSModel.Soundness
