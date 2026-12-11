module

public import RCSModel.XMSS.WotsRouting

/-! The remaining direct word copies in WOTS component9. Affine slots refer to
the same source words checked separately against semantic descriptions. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def chainPortSkeleton (component : R1cs) (ordinal : Fin 9) : Array PortWord :=
  #[.constant 0,sendWord component ordinal.val 1,.witness 1,.witness 2,
    sendWord component ordinal.val 4,.witness (10+2*ordinal.val),.witness (11+2*ordinal.val),
    .witness (30+2*ordinal.val),.witness (31+2*ordinal.val)]

def formatterPortSkeleton (component : R1cs) : Array PortWord :=
  #[.constant 0,sendWord component 9 1,.witness 0,sendWord component 9 3,sendWord component 9 4,
    .witness 1,.witness 2,.witness 3,.witness 7] ++
    Array.ofFn (fun i : Fin 18 => PortWord.witness (30+i.val))

def successorPortSkeleton (component : R1cs) : Array PortWord :=
  #[.constant 0,sendWord component 10 1,sendWord component 10 2,.witness 1,.witness 2,.witness 3,
    .witness 48,.witness 49,bitRange 1856 8,sendWord component 10 9,.witness 52,.witness 53]

structure WotsDirectPorts {program : CheckedProgram} (lookups : CertifiedWotsLookups program) : Type where
  chains : ∀ ordinal : Fin 9, lookups.decoder.source.component.sends.getD ordinal.val #[] =
    chainPortSkeleton lookups.decoder.source.component ordinal
  formatter : lookups.decoder.source.component.sends.getD 9 #[] = formatterPortSkeleton lookups.decoder.source.component
  successor : lookups.decoder.source.component.sends.getD 10 #[] = successorPortSkeleton lookups.decoder.source.component

def checkWotsDirectPorts {program : CheckedProgram} (lookups : CertifiedWotsLookups program) :
    Except String (WotsDirectPorts lookups) :=
  if chains : ∀ ordinal : Fin 9, lookups.decoder.source.component.sends.getD ordinal.val #[] =
      chainPortSkeleton lookups.decoder.source.component ordinal then
    if formatter : lookups.decoder.source.component.sends.getD 9 #[] = formatterPortSkeleton lookups.decoder.source.component then
      if successor : lookups.decoder.source.component.sends.getD 10 #[] = successorPortSkeleton lookups.decoder.source.component then
        .ok ⟨chains,formatter,successor⟩
      else .error "WOTS successor direct word routing changed"
    else .error "WOTS formatter direct word routing changed"
  else .error "WOTS chain direct word routing changed"

end RCSModel.XMSS.Production
