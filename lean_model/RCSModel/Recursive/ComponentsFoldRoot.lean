module

public import RCSModel.Recursive.ComponentsFoldExecution
public import RCSModel.Recursive.ComponentsHeaderSeed

/-! The deployed fold root dispatches 43 ordinary sumcheck rounds. The
physical output returned by one call is the input of the next, including the
nine words of duplex capacity. The prescribed challenge of each call comes
from the claimed tensor evaluation point in the public fold output. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

def FoldRootPorts (r : R1cs) (s : 46 ≤ r.sends.size) (t : 2 ≤ r.receives.size) : Prop :=
  let call := fun (i : Fin 43) (j : Nat) ↦ r.sends[3+i.val].getD j (.constant 0)
  let output := fun j ↦ r.receives[0].getD j (.constant 0)
  let cursor := fun j ↦ r.receives[1].getD j (.constant 0)
  (∀ i : Fin 43, call i 0 = .constant 0 ∧ call i 1 = .constant 29) ∧
    (∀ j : Fin 9, call 0 (2+j.val) = cursor (88+j.val)) ∧
    (∀ j : Fin 2, call 0 (11+j.val) = cursor (101+j.val)) ∧
    (∀ (i : Fin 42) (j : Fin 11), call i.succ (2+j.val) = call i.castSucc (15+j.val)) ∧
    ∀ (i : Fin 43) (j : Fin 2), call i (13+j.val) = output (6+2*i.val+j.val)

instance (r : R1cs) (s : 46 ≤ r.sends.size) (t : 2 ≤ r.receives.size) : Decidable (FoldRootPorts r s t) := by
  unfold FoldRootPorts
  infer_instance

structure CertifiedFoldRoot (source : CheckedProgram) where
  root : SourceComponent source 22
  sends : 46 ≤ root.component.sends.size
  receives : 2 ≤ root.component.receives.size
  ports : FoldRootPorts root.component sends receives

def certifyFoldRoot (source : CheckedProgram) : Except String (CertifiedFoldRoot source) := do
  let root ← sourceComponent source 22
  if sends : 46 ≤ root.component.sends.size then
    if receives : 2 ≤ root.component.receives.size then
      if shape : FoldRootPorts root.component sends receives then return ⟨root,sends,receives,shape⟩
  throw "recursive matrix-fold root round chain changed"

def foldRootSlot {r : R1cs} (s : 46 ≤ r.sends.size) (i : Fin 43) : Fin r.sends.size := ⟨3+i.val,by omega⟩

/-- The actual requests from this root frame, with consecutive calls linked by
all eleven return words and their prescribed coordinates taken from OUTPUT. -/
theorem fold_root_calls {r : R1cs} {s t} (shape : FoldRootPorts r s t)
    (width : 108 ≤ bus) (p : AbstractPermCS.Ports (Message bus) r.sends.size r.receives.size)
    (valid : (r.toConcrete bus).toAbstract.relation p) :
    let call := fun i ↦ p.send (foldRootSlot s i)
    let output := p.receive ⟨0,by omega⟩
    let cursor := p.receive ⟨1,by omega⟩
    (∀ i : Fin 43, call i ⟨0,by omega⟩ = 0 ∧ call i ⟨1,by omega⟩ = 29) ∧
    (∀ j : Fin 9, call 0 ⟨2+j.val,by omega⟩ = cursor ⟨88+j.val,by omega⟩) ∧
    (∀ j : Fin 2, call 0 ⟨11+j.val,by omega⟩ = cursor ⟨101+j.val,by omega⟩) ∧
    (∀ (i : Fin 42) (j : Fin 11), call i.succ ⟨2+j.val,by omega⟩ = call i.castSucc ⟨15+j.val,by omega⟩) ∧
    ∀ (i : Fin 43) (j : Fin 2), call i ⟨13+j.val,by omega⟩ = output ⟨6+2*i.val+j.val,by omega⟩ := by
  obtain ⟨kind,cap,prior,link,point⟩ := shape
  refine ⟨fun i ↦ ⟨sent_constant r p valid _ _ 0 (kind i).1,sent_constant r p valid _ _ 29 (kind i).2⟩,
    fun j ↦ sent_received_same r p valid _ _ _ _ (cap j),fun j ↦ sent_received_same r p valid _ _ _ _ (prior j),
    fun i j ↦ sent_sent_same r p valid _ _ _ _ (link i j),fun i j ↦ sent_received_same r p valid _ _ _ _ (point i j)⟩

end RCSModel.Recursive.Components
