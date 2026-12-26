module
public import InstallInterior
public import SpliceChart

/-!
# Full old-strip parameter charts for each restriction of a pending map

The restriction V can have either endpoint convention or consist of a
single point. Its coordinates are recovered without consulting the
subdivision on the other side.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Pending
variable {X P : Type} [LE X] [Std.IsLinearOrder X] {m N : Nat}
    {mate : Copy P X → Option (Copy P X)} {L : Nat → Layer X P X N mate}
    (H : Pending X m L) {s : Signature m N}

noncomputable def rowEval (s : Signature m N) (k : Fin m) (r : Bool) (t : X) : X := by
  classical
  exact if h : H.cell s t then H.coordinate k r t h else t

omit [Std.IsLinearOrder X] in
theorem rowEval_eq (k : Fin m) (r : Bool) {t : X} (h : H.cell s t) :
    H.rowEval s k r t = H.coordinate k r t h := by
  classical
  unfold rowEval
  rw [dite_eq_left h]

variable (V : X → Prop) (conv : ConvexI V) (sub : ∀ x, V x → H.cell s x)
    (full : H.FullLegs) (k : Fin m) (r : Bool)

noncomputable def rowChart : Strip.Chart ((L k.val).rows (s k r).1) V where
  toOld := H.rowEval s k r
  inside t ht := by
    rw [H.rowEval_eq k r (sub t ht)]
    exact (H.coordinate_spec k r t (sub t ht)).1
  orient := by
    rcases H.coordinate_order s k r with up|dn
    · left
      intro x y hx hy xy
      rw [H.rowEval_eq k r (sub x hx),H.rowEval_eq k r (sub y hy)]
      exact up x y _ _ xy
    · right
      intro x y hx hy xy
      rw [H.rowEval_eq k r (sub x hx),H.rowEval_eq k r (sub y hy)]
      exact dn x y _ _ xy
  inj t u ht hu e := by
    rw [H.rowEval_eq k r (sub t ht),H.rowEval_eq k r (sub u hu)] at e
    exact H.coordinate_inj k r _ _ e
  full := by
    let G := H.clip V conv sub
    have range (u : X) : G.imageAt s k r u ↔ ∃ t, V t ∧ H.rowEval s k r t = u := by
      rw [H.clip_image V conv sub (j:=k) r u]
      constructor
      · rintro ⟨t,ht,e⟩
        exact ⟨t,ht,(H.rowEval_eq k r (sub t ht)).trans e⟩
      · rintro ⟨t,ht,e⟩
        exact ⟨t,ht,(H.rowEval_eq k r (sub t ht)).symm.trans e⟩
    intro a b d ha hd ab bd
    exact (range b).mp (G.imageAt_convex (H.clip_full V conv sub full) s k r
      ((range a).mpr ha) ((range d).mpr hd) ab bd)

theorem rowChart_eval {t : X} (ht : V t) :
    (H.rowChart V conv sub full k r).toOld t = H.coordinate k r t (sub t ht) :=
  H.rowEval_eq k r (sub t ht)

theorem rowChart_tip {t : X} (ht : V t) :
    ((L k.val).rows (s k r).1).tip (s k r).2
      ((H.rowChart V conv sub full k r).toOld t) = H.pair.tip r t := by
  rw [H.rowChart_eval V conv sub full k r ht]
  exact (Classical.choose_spec (H.incident (sub t ht) k r)).2.1

end MISR.Walk.Overlay.Pending

