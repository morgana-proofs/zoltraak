module

public import RCSModel.XMSS.BatchController
public import RCSModel.XMSS.Ports

/-!
The controller's application meaning: it checks exactly one consecutive public
row per iteration. `Checks` is the semantic predicate discharged by the XMSS
verifier component. This layer does not assume signatures or witness advice.
-/

@[expose] public section
namespace RCSModel.XMSS.Controller

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

inductive Executes (Checks : Nat → Prop) : Nat → Nat → Prop
  | done (address : Nat) : Executes Checks address 0
  | step {address count remaining next} : remaining+1=count → next=address+1 →
      Checks address → Executes Checks next remaining → Executes Checks address count

theorem Executes.sound {Checks : Nat → Prop} {address count}
    (execution : Executes Checks address count) : ∀ i < count, Checks (address+i) := by
  induction execution with
  | done address => simp
  | @step address count remaining next countEq nextEq check continuation ih =>
    intro i hi
    by_cases zero : i = 0
    · simpa [zero] using check
    · have rest : i-1 < remaining := by omega
      have checked := ih (i-1) rest
      have index : next+(i-1) = address+i := by omega
      simpa only [index] using checked

/-- The controller relation also admits every honest consecutive sequence. -/
theorem Executes.complete {Checks : Nat → Prop} (address count : Nat)
    (checked : ∀ i < count, Checks (address+i)) : Executes Checks address count := by
  induction count generalizing address with
  | zero => exact .done address
  | succ count ih =>
    apply Executes.step (remaining := count) (next := address+1) rfl rfl
    · simpa using checked 0 (by omega)
    · apply ih
      intro i hi
      have member := checked (i+1) (by omega)
      have index : (address+1)+i = address+(i+1) := by omega
      rw [index]
      exact member

/-- Compose a real satisfied controller visit with the semantics of its two calls. -/
theorem batch_visit {Checks : Nat → Prop} {rows : Array (Array BitForm)}
    (count : AddSlice (batchNext rows) 32 (wordBitForm 128 32) (constantBitForm 1) (wordBitForm 64 32))
    (address : AddSlice (batchNext rows) 32 (wordBitForm 0 32) (constantBitForm 1) (wordBitForm 192 32))
    (width : 4 ≤ bus) (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((batchNext rows).toConcrete bus).toAbstract.relation ports)
    (verified : Checks (ports.send 0 ⟨2,by omega⟩).toNat)
    (continuation : Executes Checks (ports.send 1 ⟨2,by omega⟩).toNat (ports.send 1 ⟨3,by omega⟩).toNat) :
    Executes Checks (ports.receive 0 ⟨2,by omega⟩).toNat (ports.receive 0 ⟨3,by omega⟩).toNat := by
  have rule := batchNext_sound count address width ports valid
  apply Executes.step rule.remaining rule.nextAddress.symm
  · simpa only [rule.verifyAddress] using verified
  · exact continuation

/-- The concrete terminal receipt can only discharge a batch of length zero. -/
theorem done_visit {Checks : Nat → Prop} (width : 4 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 0 1)
    (valid : (batchDone.toConcrete bus).toAbstract.relation ports) :
    Executes Checks (ports.receive 0 ⟨2,by omega⟩).toNat (ports.receive 0 ⟨3,by omega⟩).toNat := by
  have done := (batchDone_receipt width ports valid).2.2
  rw [done]
  exact .done _

/-- A real root visit forwards its entire requested public prefix from address zero. -/
theorem entry_visit {Checks : Nat → Prop} (width : 4 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 1 1)
    (valid : (batchEntry.toConcrete bus).toAbstract.relation ports)
    (continuation : Executes Checks (ports.send 0 ⟨2,by omega⟩).toNat (ports.send 0 ⟨3,by omega⟩).toNat) :
    ∀ i < (ports.receive 0 ⟨2,by omega⟩).toNat, Checks i := by
  have origin := batchEntry_start_address (by omega : 3 ≤ bus) ports valid
  have length := batchEntry_count_link width ports valid
  have checked := continuation.sound
  simpa [origin,length] using checked

end RCSModel.XMSS.Controller
