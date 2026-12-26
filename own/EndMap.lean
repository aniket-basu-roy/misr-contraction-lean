module
public import CyclicTests

/-! # Restricting a return on both ends of a uniform piece

The original domain includes every link in the return chart. No filter
for required rather than auxiliary links appears in this operation.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Cyclic

structure ReturnMap (X : Type) [LE X] where
  dom : X → Prop
  rho : X → X
  convex : ConvexI dom
  orient : Oriented dom rho
  inj : ∀ x y, dom x → dom y → rho x = rho y → x = y
  image : ConvexI (fun y => ∃ x, dom x ∧ rho x = y)

namespace ReturnMap
variable {X : Type} [LE X] (R : ReturnMap X) {V : X → Prop}

def cut (V : X → Prop) (x : X) := R.dom x ∧ V x ∧ V (R.rho x)

theorem cut_convex (h : ConvexI V) : ConvexI (R.cut V) := by
  rintro x y z ⟨dx,hx,fx⟩ ⟨dz,hz,fz⟩ l r
  have p := pull_interval R.convex h R.orient ⟨dx,fx⟩ ⟨dz,fz⟩ l r
  exact ⟨p.1,h hx hz l r,p.2⟩

theorem cut_orient (V : X → Prop) : Oriented (R.cut V) R.rho := by
  rcases R.orient with inc|dec
  · exact .inl fun _ _ x y => inc x.1 y.1
  · exact .inr fun _ _ x y => dec x.1 y.1

theorem cut_inj {x y : X} (h : R.cut V x) (g : R.cut V y)
    (e : R.rho x = R.rho y) : x = y := R.inj x y h.1 g.1 e

variable [Std.IsLinearOrder X]

/-- Only convexity of the original image and strict order on the domain
are needed to keep the clipped image convex, in either orientation. -/
theorem cut_image (h : ConvexI V) :
    ConvexI (fun y => ∃ x, R.cut V x ∧ R.rho x = y) := by
  rintro a b c ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩ l r
  obtain ⟨y,dy,rfl⟩ := R.image ⟨x,hx.1,rfl⟩ ⟨z,hz.1,rfl⟩ l r
  refine ⟨y,⟨dy,?_,h hx.2.2 hz.2.2 l r⟩,rfl⟩
  rcases R.orient with inc|dec
  · have inv {u v : X} (du : R.dom u) (dv : R.dom v) (le : R.rho u ≤ R.rho v) : u ≤ v := by
      rcases (Std.le_total : u ≤ v ∨ v ≤ u) with lt|gt
      · exact lt
      · rw [R.inj u v du dv (Std.le_antisymm le (inc dv du gt))]
        exact Std.le_refl _
    exact h hx.2.1 hz.2.1 (inv hx.1 dy l) (inv dy hz.1 r)
  · have inv {u v : X} (du : R.dom u) (dv : R.dom v) (le : R.rho u ≤ R.rho v) : v ≤ u := by
      rcases (Std.le_total : v ≤ u ∨ u ≤ v) with lt|gt
      · exact lt
      · rw [R.inj u v du dv (Std.le_antisymm le (dec du dv gt))]
        exact Std.le_refl _
    exact h hz.2.1 hx.2.1 (inv dy hz.1 r) (inv hx.1 dy l)

def restrict (h : ConvexI V) : ReturnMap X where
  dom := R.cut V
  rho := R.rho
  convex := R.cut_convex h
  orient := R.cut_orient V
  inj _ _ := R.cut_inj
  image := R.cut_image h

end ReturnMap
end MISR.Walk.Overlay.Cyclic

