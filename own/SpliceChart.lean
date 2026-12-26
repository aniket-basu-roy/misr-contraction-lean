module
public import DecisionTests

/-! # Reparametrizing complete restrictions of an old strip -/
@[expose] public section
namespace MISR.Walk.Overlay.Strip
variable {X P : Type} [LE X]

/-- Coordinates of a whole subinterval in the old strip. The order can
reverse and the image can consist of a single parameter. -/
structure Chart (s : Strip X P X) (D : X → Prop) where
  toOld : X → X
  inside : ∀ t, D t → s.dom (toOld t)
  orient : Oriented D toOld
  inj : ∀ t u, D t → D u → toOld t = toOld u → t = u
  full : ConvexI (fun y => ∃ t, D t ∧ toOld t = y)

def Linked (s : Strip X P X) (M : Copy P X → Option (Copy P X)) :=
  ∀ t, s.dom t → ∀ i, i < s.d →
    M (flip (s.entry t i)) = some (s.entry t (i+1)) ∧
    M (s.entry t (i+1)) = some (flip (s.entry t i))

namespace Chart
variable {D : X → Prop} {s : Strip X P X} (a : Chart s D)

theorem row_order (i : Nat) (hi : i ≤ s.d) :
    Oriented D (fun t => s.level i (a.toOld t)) := by
  rcases a.orient with p|p <;> rcases s.oriented i hi with q|q
  · exact Or.inl fun x y hx hy h => q (a.inside x hx) (a.inside y hy) (p hx hy h)
  · exact Or.inr fun x y hx hy h => q (a.inside x hx) (a.inside y hy) (p hx hy h)
  · exact Or.inr fun x y hx hy h => q (a.inside y hy) (a.inside x hx) (p hx hy h)
  · exact Or.inl fun x y hx hy h => q (a.inside y hy) (a.inside x hx) (p hx hy h)

variable [Std.IsLinearOrder X]

theorem row_image (i : Nat) (hi : i ≤ s.d) :
    ConvexI (fun y => ∃ t, D t ∧ s.level i (a.toOld t) = y) := by
  rintro x y z ⟨t,ht,rfl⟩ ⟨u,hu,rfl⟩ xy yz
  have dt := a.inside t ht
  have du := a.inside u hu
  obtain ⟨v,dv,rfl⟩ := s.image i hi ⟨_,dt,rfl⟩ ⟨_,du,rfl⟩ xy yz
  have cover : ∃ w, D w ∧ a.toOld w = v := by
    rcases s.oriented i hi with inc|dec
    · have inv {x y : X} (dx : s.dom x) (dy : s.dom y) (le : s.level i x ≤ s.level i y) :
          x ≤ y := by
        rcases (Std.le_total : x ≤ y ∨ y ≤ x) with l|l
        · exact l
        · rw [s.inject i hi x y dx dy (Std.le_antisymm le (inc dy dx l))]
          exact Std.le_refl _
      exact a.full ⟨_,ht,rfl⟩ ⟨_,hu,rfl⟩ (inv dt dv xy) (inv dv du yz)
    · have inv {x y : X} (dx : s.dom x) (dy : s.dom y) (le : s.level i x ≤ s.level i y) :
          y ≤ x := by
        rcases (Std.le_total : y ≤ x ∨ x ≤ y) with l|l
        · exact l
        · rw [s.inject i hi x y dx dy (Std.le_antisymm le (dec dx dy l))]
          exact Std.le_refl _
      exact a.full ⟨_,hu,rfl⟩ ⟨_,ht,rfl⟩ (inv dv du yz) (inv dt dv xy)
  obtain ⟨w,hw,rfl⟩ := cover
  exact ⟨w,hw,rfl⟩

def single (conv : ConvexI D) (cyc : Bool) : Strip X P X where
  dom := D
  convex := conv
  d := s.d
  panel := s.panel
  level := fun i t => s.level i (a.toOld t)
  port := s.port
  oriented := a.row_order
  inject := fun i hi t u ht hu eq => a.inj t u ht hu
    (s.inject i hi _ _ (a.inside t ht) (a.inside u hu) eq)
  image := a.row_image
  cyclic := cyc

variable (conv : ConvexI D) (cyc : Bool)

theorem single_entry (t : X) (i : Nat) :
    (a.single conv cyc).entry t i = s.entry (a.toOld t) i := rfl

theorem single_tip (t : X) (r : Bool) :
    (a.single conv cyc).tip r t = s.tip r (a.toOld t) := rfl

theorem single_linked {M : Copy P X → Option (Copy P X)} (h : s.Linked M) :
    (a.single conv cyc).Linked M := fun t ht => h _ (a.inside t ht)

end Chart
end MISR.Walk.Overlay.Strip
