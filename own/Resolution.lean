module
public import Ordinary
public import CommonCut

/-! # What happens to actual pairs at the common cut

The cut is defined using consecutive cells of the uncut orbit and their
numerical boundary index. It does not refer to U or to any later deletion.
The conclusions about moving coordinates quantify over actual pairs in
the original list. No density assumption on those pairs is used.
-/
@[expose] public section
namespace MISR.Walk.Marked.Charts
open Overlay Lean.Grind
variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X]
    {P : Type} {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    {j : Fin m} (A : Charts H s j) (c : Complete X)
    (actual : List {t // H.cell s t}) (res : Fin m)


def Cut (x y : X) := Charged (A.line c) (A.marks c actual) c m res.val x y

def Touches (x y : X) := A.U c actual res x ∨ A.U c actual res y

def Joint (x y : X) :=
  ∃ b, A.Selected c actual res b ∧ (A.common c actual res).owns b x ∧
    (A.common c actual res).owns b y

theorem joint_inside {x y : X} (h : A.Joint c actual res x y) :
    A.U c actual res x ∧ A.U c actual res y := by
  obtain ⟨b,k,hx,hy⟩ := h
  exact ⟨⟨b,k,hx⟩,⟨b,k,hy⟩⟩

theorem joint_uncut {x y : X} (h : A.Joint c actual res x y) :
    ¬ A.Cut c actual res x y := by
  intro cut
  obtain ⟨b,k,hx,hy⟩ := h
  obtain ⟨d,e,dx,ey,ne⟩ := Charged.separated cut res.isLt
  let Q := A.common c actual res
  have a : Sum.inl d = b := Q.unique (b:=.inl d) dx hx
  have z : b = Sum.inl e := Q.unique (d:=.inl e) hy ey
  exact ne (Sum.inl.inj (a.trans z))

/-- A fixed actual pair is retained in the ordinary part for every
residue. Conversely, no listed moving pair has even one ordinary end. -/
theorem ordinary_actual {t : {t // H.cell s t}} (ht : t ∈ actual) :
    let x := H.coordinate j false t.val t.property
    let y := H.coordinate j true t.val t.property
    (x = y ↔ (A.layout c actual res).Free x ∨ (A.layout c actual res).Free y) ∧
    (x = y ↔ ∃ g : (A.layout c actual res).Gap,
      A.Selected c actual res (.inr g) ∧
      (A.layout c actual res).Own g x ∧ (A.layout c actual res).Own g y) := by
  intro x y
  let T := A.line c
  let R := A.layout c actual res
  have step : T.map false x = y := A.actual_step c t
  have ix : H.imageAt s j false x := ⟨t.val,t.property,rfl⟩
  have jy : H.imageAt s j true y := ⟨t.val,t.property,rfl⟩
  have fix : x = y → R.Free x :=
    fun e => A.fixed_free c actual res (step.trans e.symm)
  have back : R.Free x ∨ R.Free y → x = y := by
    rintro (hx|hy)
    · have f := (A.free_mark c actual res (A.marked c actual ht false)).mp hx
      exact (T.map_fixed false f).symm.trans step
    · have f := (A.free_mark c actual res (A.marked c actual ht true)).mp hy
      have inv : T.map true y = x := (congrArg (T.map true) step.symm).trans (T.inv false x)
      exact inv.symm.trans (T.map_fixed true f)
  refine ⟨⟨fun e => Or.inl (fix e),back⟩,?_,?_⟩
  · intro e
    obtain ⟨g,hg⟩ := R.cover (fix e)
    have overlap : H.overlap s j x := ⟨ix,e.symm ▸ jy⟩
    exact ⟨g,(A.gap_selected c actual res hg).mpr overlap,hg,e ▸ hg⟩
  · rintro ⟨g,_,hx,_⟩
    exact back (Or.inl (R.free hx))

/-- Sharp form before selection. The two unique owners differ exactly
for pairs crossing a common cut, even if both blocks will be rejected. -/
theorem cut_owners {t : {t // H.cell s t}} (ht : t ∈ actual)
    {b d : A.Common c actual res}
    (hx : (A.common c actual res).owns b (H.coordinate j false t.val t.property))
    (hy : (A.common c actual res).owns d (H.coordinate j true t.val t.property)) :
    A.Cut c actual res (H.coordinate j false t.val t.property)
      (H.coordinate j true t.val t.property) ↔ b ≠ d := by
  let Q := A.common c actual res
  have g := A.cut_iff c actual res ht
  constructor
  · intro hit
    obtain ⟨v,w,hv,hw,ne⟩ := g.mp hit
    have a : Sum.inl v = b := Q.unique (b:=.inl v) hv hx
    have z : d = Sum.inl w := Q.unique (d:=.inl w) hy hw
    exact fun eq => ne (Sum.inl.inj (a.trans (eq.trans z)))
  · intro ne
    have diff : H.coordinate j false t.val t.property ≠
        H.coordinate j true t.val t.property := by
      intro eq
      rw [eq] at hx
      exact ne (Q.unique hx hy)
    have moving := fun h => diff ((A.ordinary_actual c actual res ht).1.mpr h)
    cases b with
    | inr u =>
      exact False.elim (moving (Or.inl ((A.layout c actual res).free (g:=u) hx)))
    | inl v =>
      cases d with
      | inr u =>
        exact False.elim (moving (Or.inr ((A.layout c actual res).free (g:=u) hy)))
      | inl w => exact g.mpr ⟨v,w,hx,hy,fun eq => ne (congrArg Sum.inl eq)⟩

/-- A pair is in a single selected block exactly when it touches U
and escaped the earlier common cut. This is an equivalence for each
residue, including m = 1 and U empty. -/
theorem joint_iff {t : {t // H.cell s t}} (ht : t ∈ actual) :
    let x := H.coordinate j false t.val t.property
    let y := H.coordinate j true t.val t.property
    A.Joint c actual res x y ↔ A.Touches c actual res x y ∧ ¬ A.Cut c actual res x y := by
  intro x y
  let Q := A.common c actual res
  constructor
  · exact fun h => ⟨Or.inl (A.joint_inside c actual res h).1,A.joint_uncut c actual res h⟩
  · rintro ⟨touch,safe⟩
    obtain ⟨b,hx⟩ := Q.cover x
    obtain ⟨d,hy⟩ := Q.cover y
    have eq : b = d :=
      Classical.byContradiction fun ne => safe ((A.cut_owners c actual res ht hx hy).mpr ne)
    subst d
    exact ⟨b,touch.elim ((Q.U_iff hx).mp) ((Q.U_iff hy).mp),hx,hy⟩

theorem touching {t : {t // H.cell s t}} (ht : t ∈ actual) :
    let x := H.coordinate j false t.val t.property
    let y := H.coordinate j true t.val t.property
    A.Touches c actual res x y → A.Joint c actual res x y ∨ A.Cut c actual res x y := by
  intro x y touch
  by_cases h : A.Cut c actual res x y
  · exact Or.inr h
  · exact Or.inl ((A.joint_iff c actual res ht).mpr ⟨touch,h⟩)

theorem deleted_charged {t : {t // H.cell s t}} (ht : t ∈ actual) :
    let x := H.coordinate j false t.val t.property
    let y := H.coordinate j true t.val t.property
    ((A.U c actual res x ∧ ¬ A.U c actual res y) ∨
      (A.U c actual res y ∧ ¬ A.U c actual res x)) → A.Cut c actual res x y := by
  intro x y cross
  have touch : A.Touches c actual res x y := cross.imp And.left And.left
  apply (A.touching c actual res ht touch).resolve_left
  intro h
  obtain ⟨ux,uy⟩ := A.joint_inside c actual res h
  exact cross.elim (fun v => v.2 uy) (fun v => v.2 ux)

end MISR.Walk.Marked.Charts
