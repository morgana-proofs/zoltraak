module

public import RCSModel.Recursive.ComponentsFoldDuplex
public import RCSModel.XMSS.ChainReceipts

/-! Follow an actual tagged fold call through the global PermCS balance to
component 29 and from there to the exceptional Keccak component. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile

structure CertifiedFoldRound (source : CheckedProgram) where
  shape : source.data.components[29]? = some (.r1cs foldRoundComponent)
  calls : ProgramCallPolicy source 29 [(29,0)]

def certifyFoldCalls (source : CheckedProgram) : Except String (CertifiedFoldRound source) := do
  return ⟨(← certifyFoldRound source).down,← checkProgramCalls source 29 [(29,0)]⟩

/-- Every fold-round call emitted in a satisfying trace is tied to a real
duplex step and to the polynomial transition for the two absorbed scalars. -/
theorem fold_call_executes {source} (r : CertifiedFoldRound source) (sponges : CertifiedSponges source)
    (callees : ChainCallees source) (fits : 52 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (closed : statement.publicReceive=0) (request : Message source.data.config.bus_words)
    (sent : TraceSent trace request) (tag : request ⟨0,by omega⟩ = 0) (id : request ⟨1,by omega⟩ = 29)
    (old : KeccakState) (prior : ∀ i : Fin 9, old[16+i.val] = request ⟨2+i.val,by omega⟩) :
    ∃ c q : E,
      let next := keccakF1600 (duplexInput ⟨old,[(c,dsObserve),(q,dsObserve)],none⟩)
      messageField request 13 (by omega) = challengeOf next ∧ messageField request 24 (by omega) =
        (Accumulator.TensorSemantics.roundPolynomial (messageField request 11 (by omega)) c q).eval (challengeOf next) ∧
      ∀ i : Fin 9, next[16+i.val] = request ⟨15+i.val,by omega⟩ := by
  have ident (j : Fin source.toConcrete.n_components) (hj : j.val = 29) :
      source.toConcrete.toAbstract j = (foldRoundComponent.toConcrete source.data.config.bus_words).toAbstract := by
    have eq : source.data.components[j.val]? = some (.r1cs foldRoundComponent) := by simpa only [hj] using r.shape
    unfold Program.toAbstract
    rw [source.component_eq j foldRoundComponent eq]
  obtain ⟨p,ok,receipt,outputs⟩ := called_of_send trace valid closed (by omega) 29 _ (by change 0 < 1; decide)
    r.calls ident request sent tag id
  have perm := keccakCall_of_send sponges callees trace valid closed fits _ (outputs (0 : Fin 1))
    (sent_constant foldRoundComponent p ok (0 : Fin 1) _ 0 rfl) (sent_constant foldRoundComponent p ok (0 : Fin 1) _ 19 rfl)
  change p.receive (0 : Fin 1) = request at receipt
  subst request
  exact ⟨_,_,fold_round_duplex fits p ok perm old prior⟩

end RCSModel.Recursive.Components
