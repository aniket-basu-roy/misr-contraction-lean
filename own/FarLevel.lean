module
public import OldPath
public import ReturnRange

/-! # Physical image of the opposite slot

Fix one initial signature, version and leg. Recover the row parameter
from that leg, then evaluate the opposite slot on the very same row
list. No residual membership test is made on the far copy.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Pending
variable {X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} (H : Pending X m L) (s : Signature m N)
    (j : Fin m) (r : Bool)

noncomputable def far (t : X) : Copy P X := by
  classical
  exact if h : H.cell s t then
    ((L j.val).rows (s j r).1).tip (!(s j r).2) (H.coordinate j r t h)
  else H.pair.tip r t

def farTrack (_H : Pending X m L) (s : Signature m N) (j : Fin m) (r : Bool) : P × Bool :=
  let S := (L j.val).rows (s j r).1
  let q := !(s j r).2
  (S.panel (S.lastRow q), S.side q)

noncomputable def farLevel (t : X) : X := (H.far s j r t).1.2

theorem far_tip {t : X} (ht : H.cell s t) :
    H.far s j r t = ((L j.val).rows (s j r).1).tip (!(s j r).2)
      (H.coordinate j r t ht) := by
  classical
  unfold far
  rw [dite_eq_left ht]

theorem far_spec {t : X} (ht : H.cell s t) :
    H.far s j r t = (((H.farTrack s j r).1,H.farLevel s j r t),(H.farTrack s j r).2) := by
  unfold farLevel
  rw [H.far_tip s j r ht]
  rfl

theorem far_level {t : X} (ht : H.cell s t) :
    let S := (L j.val).rows (s j r).1
    H.farLevel s j r t = S.level (S.lastRow (!(s j r).2)) (H.coordinate j r t ht) := by
  unfold farLevel
  rw [H.far_tip s j r ht]
  rfl

theorem far_across {t : X} (ht : H.cell s t) :
    (L j.val).Across (H.pair.tip r t) (H.far s j r t) := by
  obtain ⟨dom,eq,_⟩ := Classical.choose_spec (H.incident ht j r)
  exact ⟨(s j r).1, H.coordinate j r t ht, (s j r).2, (ht.2 j r).1,
    dom,eq,(H.far_tip s j r ht).symm⟩

theorem far_inj {x y : X} (hx : H.cell s x) (hy : H.cell s y)
    (h : H.farLevel s j r x = H.farLevel s j r y) : x = y := by
  let S := (L j.val).rows (s j r).1
  apply H.coordinate_inj j r hx hy
  exact S.inject _ (S.last_le (!(s j r).2)) _ _ (H.coordinate_spec j r x hx).1
    (H.coordinate_spec j r y hy).1
    ((H.far_level s j r hx).symm.trans (h.trans (H.far_level s j r hy)))

variable [Std.IsLinearOrder X]

/-- Reversing either parametrization reverses the direction, and
reversing both restores it. -/
theorem far_order : Oriented (H.cell s) (H.farLevel s j r) := by
  let S := (L j.val).rows (s j r).1
  let q := !(s j r).2
  have dom {x : X} (hx : H.cell s x) : S.dom (H.coordinate j r x hx) :=
    (H.coordinate_spec j r x hx).1
  have lift {x y : X} (hx : H.cell s x) (hy : H.cell s y)
      (le : S.level (S.lastRow q) (H.coordinate j r x hx) ≤
        S.level (S.lastRow q) (H.coordinate j r y hy)) :
      H.farLevel s j r x ≤ H.farLevel s j r y := by
    have ex := H.far_level s j r hx
    have ey := H.far_level s j r hy
    dsimp only at ex ey
    rw [ex,ey]
    exact le
  rcases H.coordinate_order s j r with a|a <;>
    rcases S.oriented _ (S.last_le q) with b|b
  · exact Or.inl fun _ _ hx hy h => lift hx hy (b (dom hx) (dom hy) (a _ _ hx hy h))
  · exact Or.inr fun _ _ hx hy h => lift hy hx (b (dom hx) (dom hy) (a _ _ hx hy h))
  · exact Or.inr fun _ _ hx hy h => lift hy hx (b (dom hy) (dom hx) (a _ _ hx hy h))
  · exact Or.inl fun _ _ hx hy h => lift hx hy (b (dom hy) (dom hx) (a _ _ hx hy h))

/-- Full row images give an inverse for every intermediate level.
Orientation and injectivity force the inverse into the recovered
parameter range, even when the range is a singleton. -/
theorem far_image (full : H.FullLegs) :
    ConvexI (fun y => ∃ t, H.cell s t ∧ H.farLevel s j r t = y) := by
  let S := (L j.val).rows (s j r).1
  let q := !(s j r).2
  let i := S.lastRow q
  have hi : i ≤ S.d := S.last_le q
  rintro a b c ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩ ab bc
  let u := H.coordinate j r x hx
  let v := H.coordinate j r z hz
  have du : S.dom u := (H.coordinate_spec j r x hx).1
  have dv : S.dom v := (H.coordinate_spec j r z hz).1
  have eu : S.level i u = H.farLevel s j r x := (H.far_level s j r hx).symm
  have ev : S.level i v = H.farLevel s j r z := (H.far_level s j r hz).symm
  obtain ⟨w,dw,ew⟩ := S.image i hi ⟨u,du,eu⟩ ⟨v,dv,ev⟩ ab bc
  rw [← eu,← ew] at ab
  rw [← ev,← ew] at bc
  have iu : H.imageAt s j r u := ⟨_,hx,rfl⟩
  have iv : H.imageAt s j r v := ⟨_,hz,rfl⟩
  have iw : H.imageAt s j r w := by
    have convex := H.imageAt_convex full s j r
    rcases S.oriented i hi with inc|dec
    · have inv {p t : X} (dp : S.dom p) (dt : S.dom t)
          (le : S.level i p ≤ S.level i t) : p ≤ t := by
        rcases (Std.le_total : p ≤ t ∨ t ≤ p) with e|e
        · exact e
        · have eq := S.inject i hi p t dp dt (Std.le_antisymm le (inc dt dp e))
          rw [eq]; exact Std.le_refl _
      exact convex iu iv (inv du dw ab) (inv dw dv bc)
    · have inv {p t : X} (dp : S.dom p) (dt : S.dom t)
          (le : S.level i p ≤ S.level i t) : t ≤ p := by
        rcases (Std.le_total : t ≤ p ∨ p ≤ t) with e|e
        · exact e
        · have eq := S.inject i hi p t dp dt (Std.le_antisymm le (dec dp dt e))
          rw [eq]; exact Std.le_refl _
      exact convex iv iu (inv dw dv bc) (inv du dw ab)
  obtain ⟨t,ht,eq⟩ := iw
  exact ⟨t,ht,(H.far_level s j r ht).trans ((congrArg (S.level i) eq).trans ew)⟩

end MISR.Walk.Overlay.Pending

