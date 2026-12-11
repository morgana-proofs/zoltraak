module

public import RCSModel.XMSS.LeafVisits
public import RCSModel.XMSS.Statement

/-! The executable checks the descriptor and port hypotheses used by the XMSS
program soundness theorem on the canonical export of the Rust matrices. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.Extraction.PermCS

structure SoundnessCertificate (source : CheckedProgram) where
  components : CertifiedSubset source
  rom : SignerROM source
  origins : LeafOrigins source
  leaf : LeafReceipts source
  wots : WotsCallees source
  chain : ChainCallees source
  path : PathCallees source
  width : 52 ≤ source.data.config.bus_words

def checkSoundnessCertificate (source : CheckedProgram) : Except String (SoundnessCertificate source) := do
  if w : 52 ≤ source.data.config.bus_words then
    return ⟨← certifySubset source,← checkSignerROM source,← checkLeafOrigins source,← checkLeafReceipts source,
      ← checkWotsCallees source,← checkChainCallees source,← checkPathCallees source,w⟩
  else throw "XMSS cannot encode its Keccak receipts at this bus width"

end RCSModel.XMSS.Production
end
