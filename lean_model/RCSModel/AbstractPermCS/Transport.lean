module

public import RCSModel.AbstractPermCS

/-! Transport local ports along component identities without changing their
messages or natural-number slot indices. -/

@[expose] public section
namespace RCSModel.AbstractPermCS

def Ports.cast {Msg : Type} {sends receives sends' receives' : Nat}
    (ports : Ports Msg sends receives) (sent : sends = sends') (received : receives = receives') :
    Ports Msg sends' receives' where
  send slot := ports.send (Fin.cast sent.symm slot)
  receive slot := ports.receive (Fin.cast received.symm slot)

theorem Ports.cast_send {Msg : Type} {sends receives sends' receives' : Nat}
    (ports : Ports Msg sends receives) (sent : sends = sends') (received : receives = receives')
    (slot : Fin sends) :
    (ports.cast sent received).send (Fin.cast sent slot) = ports.send slot := by
  cases sent
  cases received
  rfl

theorem Ports.cast_receive {Msg : Type} {sends receives sends' receives' : Nat}
    (ports : Ports Msg sends receives) (sent : sends = sends') (received : receives = receives')
    (slot : Fin receives) :
    (ports.cast sent received).receive (Fin.cast received slot) = ports.receive slot := by
  cases sent
  cases received
  rfl

def Component.castPorts {Msg : Type} {source target : Component Msg}
    (identity : source = target) (ports : Ports Msg source.n_send source.n_receive) :
    Ports Msg target.n_send target.n_receive :=
  ports.cast (congrArg Component.n_send identity) (congrArg Component.n_receive identity)

theorem Component.castPorts_relation {Msg : Type} {source target : Component Msg}
    (identity : source = target) (ports : Ports Msg source.n_send source.n_receive)
    (valid : source.relation ports) : target.relation (castPorts identity ports) := by
  cases identity
  exact valid

theorem Component.castPorts_receive {Msg : Type} {source target : Component Msg}
    (identity : source = target) (ports : Ports Msg source.n_send source.n_receive)
    (slot : Fin source.n_receive) :
    (castPorts identity ports).receive (Fin.cast (congrArg Component.n_receive identity) slot) =
      ports.receive slot := ports.cast_receive _ _ _

theorem Component.castPorts_send {Msg : Type} {source target : Component Msg}
    (identity : source = target) (ports : Ports Msg source.n_send source.n_receive)
    (slot : Fin source.n_send) :
    (castPorts identity ports).send (Fin.cast (congrArg Component.n_send identity) slot) =
      ports.send slot := ports.cast_send _ _ _

end RCSModel.AbstractPermCS
