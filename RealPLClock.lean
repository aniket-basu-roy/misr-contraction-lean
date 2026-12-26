module
public import GlobalLanding
public import Lax610153Proofs.LinearPieces
@[expose] public section

/-! Lax clocks have finite sets of formulas. Use the upstream continuity
argument to extract knots, then cut an arbitrary convex predicate at
these knots. This includes unbounded intervals and singleton fibers. -/
namespace MISR.Integration.RealPL
open Lax610153.Schedules
open MISR.Walk.Overlay MISR.Walk.Marked

variable {D : ℝ → Prop} {f : ℝ → ℝ}

private theorem agree {x z a b c d : ℝ} (xz : x < z)
    (p : a*x+b = c*x+d) (q : a*z+b = c*z+d) : a = c ∧ b = d := by
  have mul : a * (z-x) = c * (z-x) := by
    rw [mul_sub,mul_sub]
    linarith
  have eq := mul_right_cancel₀ (sub_ne_zero.mpr (ne_of_gt xz)) mul
  subst c
  exact ⟨rfl,add_left_cancel p⟩

private theorem no_knots (cv : ConvexI D)
    (segments : ∀ l r : ℝ, D l → D r → l < r →
      ∃ m b : ℝ, m ≠ 0 ∧ ∀ x ∈ Set.Icc l r, f x = m * x + b) : PLOn D f := by
  by_cases wide : ∃ x z, D x ∧ D z ∧ x < z
  · obtain ⟨x,z,hx,hz,xz⟩ := wide
    obtain ⟨a,b,nz,eq⟩ := segments x z hx hz xz
    refine (PLOn.affine cv a b nz).congr ?_
    intro t ht
    have low : D (min x t) := by rcases min_choice x t with e|e <;> simp [e,hx,ht]
    have high : D (max z t) := by rcases max_choice z t with e|e <;> simp [e,hz,ht]
    obtain ⟨c,d,_,cover⟩ := segments _ _ low high
      (((min_le_left x t).trans_lt xz).trans_le (le_max_left z t))
    have p := (eq x ⟨le_rfl,xz.le⟩).symm.trans
      (cover x ⟨min_le_left _ _,xz.le.trans (le_max_left _ _)⟩)
    have q := (eq z ⟨xz.le,le_rfl⟩).symm.trans
      (cover z ⟨(min_le_left _ _).trans xz.le,le_max_left _ _⟩)
    obtain ⟨rfl,rfl⟩ := agree xz p q
    exact (cover t ⟨min_le_right _ _,le_max_right _ _⟩).symm
  · by_cases used : ∃ x, D x
    · obtain ⟨x,hx⟩ := used
      refine (PLOn.translate cv (f x - x)).congr ?_
      intro y hy
      have eq : y = x := le_antisymm (le_of_not_gt (fun h => wide ⟨x,y,hx,hy,h⟩))
        (le_of_not_gt (fun h => wide ⟨y,x,hy,hx,h⟩))
      rw [eq]; linarith
    exact (PLOn.translate cv 0).congr (fun x h => (used ⟨x,h⟩).elim)

private theorem cut (K : Finset ℝ) (cv : ConvexI D)
    (rule : ∀ l r : ℝ, D l → D r → l < r → (∀ t ∈ Set.Ioo l r, t ∉ K) →
      ∃ m b : ℝ, m ≠ 0 ∧ ∀ x ∈ Set.Icc l r, f x = m * x + b) : PLOn D f := by
  induction K using Finset.induction_on generalizing D with
  | empty =>
    exact no_knots cv (fun l r a b h => rule l r a b h (by simp))
  | @insert x K _ ih =>
    have left : PLOn (fun t => D t ∧ t ≤ x) f := by
      refine ih (fun _ _ _ a b l r => ⟨cv a.1 b.1 l r,r.trans b.2⟩) ?_
      intro l r hl hr lt free
      refine rule l r hl.1 hr.1 lt ?_
      intro t ht
      rw [Finset.mem_insert]
      exact not_or.mpr ⟨ne_of_lt (ht.2.trans_le hr.2),free t ht⟩
    have right : PLOn (fun t => D t ∧ x ≤ t) f := by
      refine ih (fun _ _ _ a b l r => ⟨cv a.1 b.1 l r,a.2.trans l⟩) ?_
      intro l r hl hr lt free
      refine rule l r hl.1 hr.1 lt ?_
      intro t ht
      rw [Finset.mem_insert]
      exact not_or.mpr ⟨ne_of_gt (hl.2.trans_lt ht.1),free t ht⟩
    apply (left.union right).restrict cv
    intro y hy
    exact (le_total y x).imp (fun h => ⟨hy,h⟩) (fun h => ⟨hy,h⟩)

theorem of_piecewise (src : piecewise f) (cv : ConvexI D) : PLOn D f := by
  obtain ⟨K,rule⟩ := src
  exact cut K cv (fun l r _ _ => rule l r)

theorem of_clock (c : Clock f) (cv : ConvexI D) : PLOn D f :=
  of_piecewise (Lax610153Proofs.affine_pieces c.cont c.affine) cv

theorem entire (c : Clock f) : PLOn (fun _ => True) f :=
  of_clock c (fun _ _ _ _ _ _ _ => trivial)

theorem complete : Complete ℝ := by
  intro A nonempty bounded
  exact ⟨sSup {t | A t},fun _ h => le_csSup bounded h,fun _ h => csSup_le nonempty h⟩

end MISR.Integration.RealPL
