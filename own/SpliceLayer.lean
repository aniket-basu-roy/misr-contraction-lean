module
public import SpliceParts

/-! # From a partition of the old parameters to a new layer

The primitive output lists are independent. Each list has a fixed row
bijection and one or two charts on its full domain. A partition of old
list parameters then transports the old row ownership exactly, even
where two distinct inputs to a splice use different parts of the same
old list.
-/
@[expose] public section
namespace MISR.Walk.Overlay
variable {X P : Type} [LE X] {N n : Nat} {mate M : Copy P X → Option (Copy P X)}

structure Assembly (L : Layer X P X N mate) (M : Copy P X → Option (Copy P X)) where
  dom : X → Prop
  two : Bool
  idx : Bool → Fin N
  u : Bool → X → X
  cyc : Bool
  parts : Parts L dom two idx u cyc M
  inside : ∀ r t, dom t → (L.rows (idx r)).dom (u r t)
  words : Word (Copy P X) → Prop

namespace Assembly
variable {L : Layer X P X N mate}

theorem lift_row (a : Assembly L M) {i : Nat} {t : X}
    (hi : i ≤ a.parts.strip.d) (ht : a.parts.strip.dom t) :
    L.rowAt (a.idx (a.parts.side i)) (a.parts.row i) (a.u (a.parts.side i) t)
      (a.parts.strip.entry t i).1 :=
  ⟨(a.parts.valid i hi).2,a.inside _ t (a.parts.dom ▸ ht),(a.parts.vertex t i hi).symm⟩

variable (f : Fin n → Assembly L M)
    (uniq : ∀ i j r s t v, (r = false ∨ (f i).two = true) → (s = false ∨ (f j).two = true) →
      (f i).dom t → (f j).dom v → (f i).idx r = (f j).idx s → (f i).u r t = (f j).u s v →
      i = j ∧ r = s ∧ t = v)
    (all : ∀ a x, (L.rows a).dom x → ∃ i r t, (r = false ∨ (f i).two = true) ∧
      (f i).dom t ∧ (f i).idx r = a ∧ (f i).u r t = x)

def layer : Layer X P X n M where
  rows i := (f i).parts.strip
  separate := by
    intro i d j e t v hd he ht hv diff eq
    have left := (f i).lift_row hd ht
    have right := (f j).lift_row he hv
    rw [eq] at left
    obtain ⟨idx,row,old⟩ := L.row_unique left right
    obtain ⟨same,side,_⟩ := uniq i j _ _ t v ((f i).parts.valid d hd).1
      ((f j).parts.valid e he).1 ((f i).parts.dom ▸ ht) ((f j).parts.dom ▸ hv) idx old
    subst j
    exact diff.elim (fun h => h rfl) (fun h => h ((f i).parts.inj d e hd he side row))
  links i := (f i).parts.linked
  cyclicWords i := (f i).words

theorem preimage {i : Fin n} {d : Nat} {t : X} {v : P × X}
    (h : (layer f uniq).rowAt i d t v) :
    ∃ r j, (r = false ∨ (f i).two = true) ∧ (f i).dom t ∧
      L.rowAt ((f i).idx r) j ((f i).u r t) v := by
  obtain ⟨hd,ht,rfl⟩ := h
  change (f i).parts.strip.dom t at ht
  exact ⟨_,_,((f i).parts.valid d hd).1,(f i).parts.dom ▸ ht,(f i).lift_row hd ht⟩

include all in
theorem image {a : Fin N} {j : Nat} {x : X} {v : P × X} (h : L.rowAt a j x v) :
    ∃ i r t d, (layer f uniq).rowAt i d t v ∧ (f i).parts.side d = r ∧
      (f i).idx r = a ∧ (f i).parts.row d = j ∧ (f i).u r t = x := by
  obtain ⟨i,r,t,used,ht,idx,coord⟩ := all a x h.2.1
  obtain ⟨d,hd,side,row⟩ := (f i).parts.onto r used j (idx.symm ▸ h.1)
  refine ⟨i,r,t,d,⟨hd,?_,?_⟩,side,idx,row,coord⟩
  · change (f i).parts.strip.dom t
    rw [(f i).parts.dom]
    exact ht
  · change ((f i).parts.strip.entry t d).1 = v
    rw [(f i).parts.vertex t d hd,side,idx,coord,row]
    exact h.2.2

include all in
theorem covered (v : P × X) : (layer f uniq).covered v ↔ L.covered v := by
  constructor
  · rintro ⟨i,d,t,h⟩
    obtain ⟨r,j,_,_,old⟩ := preimage f uniq h
    exact ⟨_,_,_,old⟩
  · rintro ⟨a,j,x,h⟩
    obtain ⟨i,r,t,d,here,_⟩ := image f uniq all h
    exact ⟨_,_,_,here⟩

end Assembly
end MISR.Walk.Overlay
