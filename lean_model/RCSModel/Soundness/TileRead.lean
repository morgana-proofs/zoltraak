module

public import RCSModel.Soundness.TileExtension

/-! The unique dense witness address selected by a tile. The low address bits
encode the instance. The next bits encode the column within that tile. -/

@[expose] public section
namespace RCSModel.Soundness.Tiling

open RCSModel.Standalone

def sourceAddress (t : Tile) (column instanceId : Nat) : Nat :=
  let b := t.instanceBits.toNat
  let a := t.localBits.toNat
  t.sourceOffset.toNat / 2^(a+b) * 2^(a+b) +
    (column%2^a)*2^b + instanceId%2^b

private theorem divBound {x w free : Nat} (h : x < 2^w) (enough : free ≤ w) :
    x/2^free < 2^(w-free) := by
  apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
  rwa [← pow_add,Nat.sub_add_cancel enough]

private theorem match_div {x start w free : Nat} (hx : x < 2^w) (hstart : start < 2^w)
    (hf : free ≤ w) (eq : matchesBits (w-free) (x/2^free) (start/2^free)) :
    x/2^free = start/2^free := by
  simpa only [matchesBits, Nat.mod_eq_of_lt (divBound hx hf),
    Nat.mod_eq_of_lt (divBound hstart hf)] using eq

/-- This conclusion holds independently for each tile, also when other tiles
touch the same local address. -/
theorem TileAddress.read {t : Tile} {s : Standalone.Layout} {na ny nz ns a y z src : Nat}
    (matchAddr : TileAddress t s na ny nz ns a y z src)
    (srcBound : src < 2^ns) (offsetBound : t.sourceOffset.toNat < 2^ns)
    (fits : t.localBits.toNat+t.instanceBits.toNat ≤ ns) : src = sourceAddress t a y := by
  obtain ⟨_,_,_,upper,low,mid⟩ := matchAddr
  have upperEq := match_div srcBound offsetBound fits upper
  let b := t.instanceBits.toNat
  let l := t.localBits.toNat
  have high : (src/2^b)/2^l = t.sourceOffset.toNat/2^(l+b) := by
    rw [Nat.div_div_eq_div_mul,← pow_add, Nat.add_comm]
    exact upperEq
  change y%2^b = src%2^b at low
  change a%2^l = (src/2^b)%2^l at mid
  change src = _ * 2^(l+b) + a%2^l * 2^b + y%2^b
  calc
    src = (src/2^b)*2^b + src%2^b := by rw [Nat.mul_comm,Nat.div_add_mod]
    _ = ((src/2^b)/2^l*2^l + (src/2^b)%2^l)*2^b + src%2^b := by
      rw [Nat.mul_comm ((src/2^b)/2^l),Nat.div_add_mod]
    _ = _ := by rw [high, ← mid, ← low, pow_add]; ring

/-- A set bit in the instance count allocates a block which ends at or before
that count. Consequently a tile cannot manufacture visits in the padded suffix. -/
theorem TileAddress.instance_live {t : Tile} {s : Standalone.Layout} {na ny nz ns a y z src : Nat}
    (matchAddr : TileAddress t s na ny nz ns a y z src)
    (valid : t.valid s = true) (fits : t.instanceBits.toNat ≤ ny)
    (yBound : y < 2^ny)
    (countBound : (s.statement.counts.getD t.component.toNat 0).toNat ≤ 2^ny) :
    y < (s.statement.counts.getD t.component.toNat 0).toNat := by
  let n := (s.statement.counts.getD t.component.toNat 0).toNat
  let b := t.instanceBits.toNat
  let first := (n >>> (b+1)) <<< (b+1)
  obtain ⟨_,_,ymatch,_⟩ := matchAddr
  have bit : n.testBit b = true := by
    unfold Tile.valid at valid
    cases ht : s.key.components[t.component.toNat]? <;> simp [ht] at valid
    grind
  have div : (n/2^b)%2 = 1 := by simpa only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] using bit
  have form : first = ((n/2^b)/2 * 2)*2^b := by
    simp only [first,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,pow_succ,Nat.div_div_eq_div_mul]
    ring
  have ends : first + 2^b ≤ n := by
    have h := Nat.mod_add_div (n/2^b) 2
    rw [div] at h
    calc
      first + 2^b = ((n/2^b)/2 * 2 + 1) * 2^b := by rw [form, Nat.add_mul, one_mul]
      _ = n/2^b * 2^b := by congr 1; omega
      _ ≤ n := Nat.div_mul_le_self _ _
  have fb : first < 2^ny := by have := Nat.two_pow_pos b; change n ≤ _ at countBound; omega
  have same : y/2^b = first/2^b := match_div yBound fb fits ymatch
  have yp := Nat.div_add_mod y (2^b)
  have rem := Nat.mod_lt y (Nat.two_pow_pos b)
  rw [same, form, Nat.mul_div_cancel _ (Nat.two_pow_pos b)] at yp
  rw [form] at ends
  rw [Nat.mul_comm (2^b)] at yp
  change y < n
  omega

/-- Matching the fixed high bits places the column in the tile's aligned interval. -/
theorem TileAddress.local_bounds {t : Tile} {s : Standalone.Layout} {na ny nz ns a y z src : Nat}
    (hit : TileAddress t s na ny nz ns a y z src) (valid : t.valid s = true)
    (hna : na = s.key.inputBits) (ha : a < 2^na) :
    t.localOffset.toNat ≤ a ∧ a < t.localOffset.toNat + 2^t.localBits.toNat := by
  subst na
  obtain ⟨_,axis,_⟩ := hit
  have alignedTile : aligned s.key.inputBits t.localBits.toNat t.localOffset.toNat = true := by
    unfold Tile.valid at valid
    cases h : s.key.components[t.component.toNat]? <;> simp [h] at valid
    grind
  simp only [aligned,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at alignedTile
  obtain ⟨⟨fits,start⟩,alignedOffset⟩ := alignedTile
  have block := match_div ha start fits axis
  have ax := Nat.div_add_mod a (2^t.localBits.toNat)
  have origin := Nat.div_add_mod t.localOffset.toNat (2^t.localBits.toNat)
  have rest := Nat.mod_lt a (Nat.two_pow_pos t.localBits.toNat)
  rw [block] at ax
  rw [alignedOffset,Nat.add_zero] at origin
  omega

/-- At the actual key dimensions the tile belongs to the addressed component.
A bit tile cannot supply a native word in a mixed frame, or vice versa. -/
theorem TileAddress.typed {t : Tile} {s : Standalone.Layout} {ns a y z src : Nat}
    (hit : TileAddress t s s.key.inputBits s.header.instanceBits.toNat s.key.componentBits ns a y z src)
    (valid : t.valid s = true) (keyOk : s.key.admissible = true)
    (ha : a < 2^s.key.inputBits) (hz : z < 2^s.key.componentBits) :
    t.component.toNat = z ∧ ∃ c, s.key.components[z]? = some c ∧ c.viewAt a = t.view := by
  have interval := hit.local_bounds valid rfl ha
  obtain ⟨target,_,_⟩ := hit
  have capacity : s.key.components.length ≤ 2^s.key.componentBits := by
    simp only [Key.admissible,Bool.and_eq_true,decide_eq_true_eq] at keyOk
    exact keyOk.1.1.1.1.1.1.1.1.1.1
  unfold Tile.valid at valid
  cases h : s.key.components[t.component.toNat]? with
  | none => simp [h] at valid
  | some c =>
    have tag := (List.getElem?_eq_some_iff.mp h).1.trans_le capacity
    have same : z = t.component.toNat := by
      simpa only [matchesBits,Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt tag] using target
    subst z
    refine ⟨rfl,c,h,?_⟩
    simp [h,aligned] at valid
    let l := t.localBits.toNat
    let base := t.localOffset.toNat
    change base ≤ a ∧ a < base+2^l at interval
    have ends : c.viewAt base = t.view ∧ c.viewAt (base+2^l-1) = t.view := by grind
    cases hc : c.booleanWords with
    | none => simpa [Component.viewAt,hc] using ends.1
    | some w =>
      simp only [Component.viewAt,hc] at ends ⊢
      by_cases h1 : a < 64*w
      · have first : base < 64*w := by omega
        simpa only [ite_eq_left first,ite_eq_left h1] using ends.1
      · have last : ¬base+2^l-1 < 64*w := by omega
        simpa only [ite_eq_right last,ite_eq_right h1] using ends.2

end RCSModel.Soundness.Tiling
