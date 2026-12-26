module
public import RealPLLanding
@[expose] public section

/-! Use the supplied finite marks unchanged in every returning treatment.
Nonreturning cells require no list and accept every parameter. -/
namespace MISR.Integration.Global.Landing
open Lax610153.Groups Lax610153.Spines Lax610153.Levels
open Lax610153.Intervals (added)
open MISR.Walk MISR.Walk.Overlay
open Destination
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {D : FrameData h}

abbrev Key (A : Landing D t e) :=
  Plan.Label (added A.G A.H A.K) (m k) (capacity k D.size t.A.M.ncard)

abbrev Marks (A : Landing D t e) :=
  ∀ a : A.Key, List {x // (A.P.pending a.1).cell a.2 x}

namespace Prepared
variable {A : Landing D t e} (p : A.Prepared) (ts : A.Marks)

noncomputable def family : Marked.Family (added A.G A.H A.K) ℝ (m k) A.Y where
  ids := A.P.ids
  all := A.P.all
  pending := A.P.pending
  matching := by
    intro a b r s x y hx hy eq
    obtain ⟨h,g,_⟩ := A.P.matching a b r s x y hx hy eq
    exact ⟨h,g⟩
  treatment := fun a =>
    if ret : (A.P.pending a.1).Internal a.2 then
      .returning ret.choose (p.charts a.1 a.2 ret.choose ret.choose_spec).some (ts a)
    else .plain ret

theorem actual_iff (a : A.Key) (x : {x // (A.P.pending a.1).cell a.2 x}) :
    ((p.family ts).treatment a).actual x ↔ ¬ (A.P.pending a.1).Internal a.2 ∨ x ∈ ts a := by
  by_cases ret : (A.P.pending a.1).Internal a.2
  · simp [family,ret,Marked.Treatment.actual]; exact Iff.rfl
  · simp [family,ret,Marked.Treatment.actual]

theorem actual (a : A.Key) (x : {x // (A.P.pending a.1).cell a.2 x}) (hx : x ∈ ts a) :
    ((p.family ts).treatment a).actual x :=
  (p.actual_iff ts a x).mpr (Or.inr hx)

theorem returning (a : A.Key) (ret : (A.P.pending a.1).Internal a.2) :
    (p.family ts).treatment a =
      .returning ret.choose (p.charts a.1 a.2 ret.choose ret.choose_spec).some (ts a) := by
  simp only [family,dif_pos ret]

theorem plain (a : A.Key) (free : ¬ (A.P.pending a.1).Internal a.2) :
    (p.family ts).treatment a = .plain free := by
  simp only [family,dif_neg free]

end Prepared
end MISR.Integration.Global.Landing
