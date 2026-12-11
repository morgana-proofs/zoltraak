module

public import RCSModel.Extraction.ComponentRelation

/-! Destination coordinates of the sparse entries. A common query can
assign an arbitrary field weight to each output row. Weighting the entries
and then contracting equals applying that weight to the component row. -/

@[expose] public section
namespace RCSModel.Extraction.PermCS.NativeAgreement

open RCSModel.R1CSKeccakPermCS

def Tagged (id channel row : Nat) (xs : List Entry) : Prop :=
  ∀ e ∈ xs, e.component = id ∧ e.channel.val = channel%8 ∧ e.row = row

private theorem emit_tagged (id ch row : Nat) (col : Option Nat) (v : F128) :
    Tagged id ch row (emit id ch row col v) := by
  unfold emit
  split <;> simp [Tagged]

private theorem Tagged.append {id ch row x y} (a : Tagged id ch row x) (b : Tagged id ch row y) :
    Tagged id ch row (x++y) := by
  intro e he
  exact (List.mem_append.mp he).elim (a e) (b e)

private theorem flat_tagged {α : Type} (xs : List α) {f : α → List Entry} {id ch row}
    (tag : ∀ x, Tagged id ch row (f x)) : Tagged id ch row (xs.flatMap f) := by
  intro e he
  obtain ⟨x,_,mem⟩ := List.mem_flatMap.mp he
  exact tag x _ mem

theorem port_tagged (id ch r : Nat) (layout : Layout) (w : PortWord) :
    Tagged id ch r (lowerPort id ch r layout w) := by
  unfold lowerPort
  cases layout.booleanWords with
  | some p => exact (flat_tagged _ (fun _ ↦ emit_tagged _ _ _ _ _)).append (emit_tagged _ _ _ _ _)
  | none =>
    cases layout.view with
    | word => cases w <;> first | exact emit_tagged _ _ _ _ _ | simp [Tagged]
    | bit => exact (flat_tagged _ (fun b ↦ flat_tagged _ (fun j ↦ emit_tagged _ _ _ _ _))).append (emit_tagged _ _ _ _ _)

theorem native_tagged (id ch r : Nat) (f : NativeForm) : Tagged id ch r (lowerNativeForm id ch r f) :=
  (emit_tagged _ _ _ _ _).append (flat_tagged _ (fun _ ↦ emit_tagged _ _ _ _ _))

theorem boolean_tagged (id s r : Nat) (f : BitForm) : Tagged id (3+s) r (lowerBooleanForm id s r f) := by
  apply Tagged.append _ (flat_tagged _ (fun j ↦ emit_tagged _ _ _ _ _))
  split <;> first | exact emit_tagged _ _ _ _ _ | simp [Tagged]

def weighted (weight : Nat → Nat → Nat → F128) (read : Nat → Nat → F128) (e : Entry) : F128 :=
  weight e.component e.channel.val e.row * sparseValue (read e.component) e

theorem row_weight {id channel row : Nat} {xs : List Entry} (tags : Tagged id channel row xs)
    (weight : Nat → Nat → Nat → F128) (read : Nat → Nat → F128) :
    (xs.map (weighted weight read)).sum =
      weight id (channel%8) row * (xs.map (sparseValue (read id))).sum := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    have ⟨hi,hc,hr⟩ := tags e (by simp)
    have rest : Tagged id channel row xs := fun e' mem ↦ tags e' (List.mem_cons_of_mem _ mem)
    simp only [List.map_cons,List.sum_cons,ih rest,mul_add,weighted,hi,hc,hr]

theorem flat_sum {α β : Type} (f : β → F128) (xs : List α) (body : α → List β) :
    ((xs.flatMap body).map f).sum = (xs.map fun x ↦ ((body x).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

/-- The component's actual sparse entry list contracts as a sum of row
contractions. In particular setting the target weight to a Boolean point
selects the corresponding row. -/
theorem component_weight (c : R1cs) (layout : Layout) (id stride : Nat)
    (weight : Nat → Nat → Nat → F128) (read : Nat → Nat → F128) :
    ((lowerComponent id stride c layout).map (weighted weight read)).sum =
      ((List.range 3).map (fun side ↦ (c.boolean.toList.zipIdx.map (fun (forms,r) ↦
        weight id ((3+side)%8) r * ((lowerBooleanForm id side r (forms.getD side {})).map (sparseValue (read id))).sum)).sum)).sum +
      (c.native.toList.zipIdx.map (fun (forms,r) ↦ (forms.toList.zipIdx.map (fun (form,side) ↦
        weight id (side%8) r * ((lowerNativeForm id side r form).map (sparseValue (read id))).sum)).sum)).sum +
      ([(6,c.sends),(7,c.receives)].map (fun (ch,ports) ↦ (ports.toList.zipIdx.map (fun (port,slot) ↦
        (port.toList.zipIdx.map (fun (w,i) ↦ weight id (ch%8) (slot*stride+i) *
          ((lowerPort id ch (slot*stride+i) layout w).map (sparseValue (read id))).sum)).sum)).sum)).sum := by
  simp only [lowerComponent,List.map_append,List.sum_append,flat_sum,
    row_weight (boolean_tagged _ _ _ _),row_weight (native_tagged _ _ _ _),row_weight (port_tagged _ _ _ _ _)]

end RCSModel.Extraction.PermCS.NativeAgreement
