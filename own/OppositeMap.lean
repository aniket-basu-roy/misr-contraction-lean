module
public import EndImages

/-! # Disjoint opposite-end images

The function F takes a level on an actual terminal track, rather than
an atom parameter. The arbitrary value outside the track is never used.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Plan
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}

namespace Leg
variable (e : B.Leg) (pos : 0 < m)

noncomputable def F (x : X) : X := by
  classical
  exact if h : e.source x then e.dst pos (Classical.choose h) else x

theorem eval {t : X} (h : e.1.dom t) : e.F pos (e.src t) = e.dst pos t := by
  classical
  have g : e.source (e.src t) := ⟨t,h,rfl⟩
  rw [F,dite_eq_left g,e.src_inj (Classical.choose_spec g).1 h (Classical.choose_spec g).2]

theorem range_iff (y : X) : e.image pos y ↔ ∃ x, e.source x ∧ e.F pos x = y := by
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,⟨t,ht,rfl⟩,e.eval pos ht⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,(e.eval pos ht).symm⟩

theorem map_inj {x y : X} (hx : e.source x) (hy : e.source y)
    (same : e.F pos x = e.F pos y) : x = y := by
  obtain ⟨s,hs,rfl⟩ := hx
  obtain ⟨t,ht,rfl⟩ := hy
  rw [e.eval pos hs,e.eval pos ht] at same
  exact congrArg e.src (e.dst_inj pos hs ht same)

theorem path_at {x : X} (hx : e.source x) :
    (L (e.winner pos).val).Across (atLevel e.track x)
      (atLevel (e.outTrack pos) (e.F pos x)) := by
  obtain ⟨s,hs,rfl⟩ := hx
  rw [e.eval pos hs,← e.opposite_eq pos hs]
  exact e.across pos hs

theorem map_detects {x : X} (hx : e.source x) {y : Copy P X} (free : mate y = none) :
    (∃ k : Fin m, (L k.val).Across (atLevel e.track x) y) ↔
      atLevel (e.outTrack pos) (e.F pos x) = y := by
  obtain ⟨s,hs,rfl⟩ := hx
  rw [e.eval pos hs,← e.opposite_eq pos hs]
  exact e.detects pos hs free

/-- Different versions may maximize at the two sources. Neither the
common opposite end nor even its level needs to be a residual point. -/
theorem disjoint {a b : B.Leg} (ne : a ≠ b) {x y : X} (hx : a.source x) (hy : b.source y) :
    atLevel (a.outTrack pos) (a.F pos x) ≠ atLevel (b.outTrack pos) (b.F pos y) := by
  intro eq
  obtain ⟨tr,lev⟩ := atLevel_eq.mp eq
  apply ne
  apply image_unique pos (a:=a) (b:=b) (z:=b.F pos y) tr
  · exact (a.range_iff pos _).mpr ⟨x,hx,lev⟩
  · exact (b.range_iff pos _).mpr ⟨y,hy,rfl⟩

variable [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]

theorem strict :
    (∀ x y, e.source x → e.source y → x < y → e.F pos x < e.F pos y) ∨
    (∀ x y, e.source x → e.source y → x < y → e.F pos y < e.F pos x) := by
  have up (inc : ∀ ⦃s t⦄, e.1.dom s → e.1.dom t → s ≤ t → e.src s ≤ e.src t)
      {s t} (hs : e.1.dom s) (ht : e.1.dom t) (lt : e.src s < e.src t) : s ≤ t :=
    Std.le_of_not_ge (fun ts => (Std.not_le.mpr lt) (inc ht hs ts))
  have down (dec : ∀ ⦃s t⦄, e.1.dom s → e.1.dom t → s ≤ t → e.src t ≤ e.src s)
      {s t} (hs : e.1.dom s) (ht : e.1.dom t) (lt : e.src s < e.src t) : t ≤ s :=
    Std.le_of_not_ge (fun st => (Std.not_le.mpr lt) (dec hs ht st))
  have lift {s t} (hs : e.1.dom s) (ht : e.1.dom t) (ne : e.src s ≠ e.src t)
      (le : e.dst pos s ≤ e.dst pos t) : e.F pos (e.src s) < e.F pos (e.src t) := by
    rw [e.eval pos hs,e.eval pos ht]
    exact Std.lt_of_le_of_ne le (fun eq => ne (congrArg e.src (e.dst_inj pos hs ht eq)))
  rcases e.source_order with a|a <;> rcases e.dst_order pos with b|b
  · left
    rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩ lt
    exact lift hs ht (Std.ne_of_lt lt) (b hs ht (up a hs ht lt))
  · right
    rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩ lt
    exact lift ht hs (Ne.symm (Std.ne_of_lt lt)) (b hs ht (up a hs ht lt))
  · right
    rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩ lt
    exact lift ht hs (Ne.symm (Std.ne_of_lt lt)) (b ht hs (down a hs ht lt))
  · left
    rintro _ _ ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩ lt
    exact lift hs ht (Std.ne_of_lt lt) (b ht hs (down a hs ht lt))

/-- All parts of the lemma, on actual level sets, including auxiliary
coordinates. All occurrences of the order are restricted to the source. -/
theorem opposite_end_images (full : B.Full) :
    ConvexI e.source ∧ ConvexI (e.image pos) ∧
    ((∀ x y, e.source x → e.source y → x < y → e.F pos x < e.F pos y) ∨
     (∀ x y, e.source x → e.source y → x < y → e.F pos y < e.F pos x)) ∧
    (∀ x y, e.source x → e.source y → e.F pos x = e.F pos y → x = y) ∧
    (∀ y, e.image pos y ↔ ∃ x, e.source x ∧ e.F pos x = y) ∧
    (∀ x, e.source x → ∀ y, mate y = none →
      ((∃ k : Fin m, (L k.val).Across (atLevel e.track x) y) ↔
        atLevel (e.outTrack pos) (e.F pos x) = y)) ∧
    (∀ b : B.Leg, e ≠ b → ∀ x y, e.source x → b.source y →
       atLevel (e.outTrack pos) (e.F pos x) ≠ atLevel (b.outTrack pos) (b.F pos y)) :=
  ⟨e.source_interval full,e.image_interval pos full,e.strict pos,
    fun _ _ hx hy => e.map_inj pos hx hy,e.range_iff pos,
    fun _ hx _ free => e.map_detects pos hx free,fun _ ne _ _ hx hy => disjoint pos ne hx hy⟩

end Leg
end MISR.Walk.Overlay.Plan
