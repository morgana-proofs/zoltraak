module

public import RCSModel.Recursive.ComponentsHeaderPositions
public import RCSModel.Recursive.ComponentsHeaderFlow

/-! Canonical positions of all nine words in one authenticated child signer
row, including the last edge to the first word of the following row. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

theorem header_row_edges {program} (c : CertifiedHeaderCursors program) (width : 11 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) c.header.source.component.sends.size
      c.header.source.component.receives.size)
    (valid : (c.header.source.component.toConcrete bus).toAbstract.relation ports) :
    let row := ports.receive c.header.input.slot ⟨2,by omega⟩
    ∃ next : UInt64, row.toNat+1 = next.toNat ∧ next.toNat < 2^32 ∧
      (∀ i : Fin 9, ports.send (c.header.word i).slot ⟨2,by omega⟩ = rowCursor row i.val) ∧
      (∀ i : Fin 8, ports.send (c.header.word ⟨i.val,by omega⟩).slot ⟨3,by omega⟩ =
        rowCursor row (1+i.val)) ∧ ports.send (c.header.word 8).slot ⟨3,by omega⟩ = rowCursor next 0 := by
  intro row
  have links := (header_row_serialization c.header width ports valid).2.2.2
  obtain ⟨frame,bits,native,sent,received⟩ := valid
  change Frame (64*c.header.source.component.witnessWords) at frame
  have words := c.words
  have input := c.header.input.received_projection (component := c.header.source.component) ports frame received
  have output (i : Fin 9) := (c.header.word i).sent_projection (component := c.header.source.component) ports frame sent
  have get := input ⟨2,by omega⟩
  change evalWord (bitRange 0 32) frame.toField = word_to_F128 row at get
  have old : row = sliceWord frame 0 32 := word_to_F128_injective
    (get.symm.trans (bitRange_sliceWord frame 0 32 (by decide) (by omega)))
  have starts (i : Fin 9) : ports.send (c.header.word i).slot ⟨2,by omega⟩ = rowCursor row i.val := by
    have pos := output i ⟨2,by omega⟩
    change evalWord (.witness (12+i.val)) frame.toField = _ at pos
    rw [old]
    exact word_to_F128_injective (pos.symm.trans (cursor_equation_word frame bits native
      c.prefixWords (by omega) 0 (12+i.val) i.val (by decide) (by omega) c.oldRange (c.current i)))
  refine ⟨sliceWord frame 64 32,?_,sliceWord_bound _ _ _ (by decide),starts,?_,?_⟩
  · rw [old]
    exact slice_add_constant frame bits 0 1 64 (by omega) (by omega) (by decide) c.increment
  · intro i
    exact (links i).trans (starts ⟨1+i.val,by omega⟩)
  · have pos := output (8 : Fin 9) ⟨3,by omega⟩
    change evalWord (.witness 11) frame.toField = _ at pos
    exact word_to_F128_injective (pos.symm.trans (cursor_equation_word frame bits native
      c.prefixWords (by omega) 1 11 0 (by decide) (by decide) c.nextRange c.next))

end RCSModel.Recursive.Components
