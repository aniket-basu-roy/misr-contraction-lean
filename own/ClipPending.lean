module
public import Cases

/-! # Restricting an atom without changing the old path system

The new parameter domain may be any interval in the given atom. The
original tips, old slots and row parameters remain unchanged. An internal
conflict anywhere in this restriction would transport to a coincidence
of the two parameter ranges in the original witnessing version.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Pending

variable {X P : Type} [LE X] {N m : Nat}
    {mate : Copy P X → Option (Copy P X)} {L : Nat → Layer X P X N mate}
    (H : Pending X m L) {s : Signature m N} {j : Fin m} (V : X → Prop)
    (conv : ConvexI V) (sub : ∀ x, V x → H.cell s x)

def clip : Pending X m L where
  pair := {
    dom := V
    convex := conv
    panel := H.pair.panel
    port := H.pair.port
    level := H.pair.level
    order := by
      intro r
      rcases H.pair.order r with f|f
      · exact Or.inl (fun _ _ hx hy le => f (sub _ hx).1 (sub _ hy).1 le)
      · exact Or.inr (fun _ _ hx hy le => f (sub _ hx).1 (sub _ hy).1 le)
    inject := fun r x y hx hy => H.pair.inject r x y (sub x hx).1 (sub y hy).1 }
  free x h := H.free x (sub x h).1
  covered x h := H.covered x (sub x h).1
  path x h := H.path x (sub x h).1

theorem clip_dom : (H.clip V conv sub).pair.dom = V := rfl

theorem clip_tip (r : Bool) (t : X) :
    (H.clip V conv sub).pair.tip r t = H.pair.tip r t := rfl

theorem clip_cell (x : X) : (H.clip V conv sub).cell s x ↔ V x :=
  ⟨And.left,fun h => ⟨h,(sub x h).2⟩⟩

theorem clip_coordinate (r : Bool) (x : X) (h : (H.clip V conv sub).cell s x) :
    (H.clip V conv sub).coordinate j r x h = H.coordinate j r x (sub x h.1) := rfl

theorem clip_image (r : Bool) (x : X) :
    (H.clip V conv sub).imageAt s j r x ↔
      ∃ t, ∃ ht : V t, H.coordinate j r t (sub t ht) = x := by
  constructor
  · rintro ⟨t,h,e⟩
    exact ⟨t,h.1,e⟩
  · rintro ⟨t,h,e⟩
    exact ⟨t,(H.clip_cell V conv sub t).mpr h,e⟩

/-- Rechart a coincidence from any witnessing version without changing
the original pair parameters at its ends. -/
theorem coincidence (R : H.InternalAt s j) {k : Fin m} (T : H.InternalAt s k)
    {x y : X} (hx : H.cell s x) (hy : H.cell s y)
    (same : H.coordinate k false x hx = H.coordinate k true y hy) :
    H.coordinate j false x hx = H.coordinate j true y hy := by
  let u := H.coordinate k false x hx
  have hu : H.overlap s k u := ⟨⟨x,hx,rfl⟩,⟨y,hy,same.symm⟩⟩
  have ax : T.addr false u = x := T.addr_of_coordinate false hx
  have ay : T.addr true u = y :=
    (congrArg (T.addr true) same).trans (T.addr_of_coordinate true hy)
  have ex := coordinate_congr j false (T.inside hu false) hx ax
  have ey := coordinate_congr j true (T.inside hu true) hy ay
  exact ex.symm.trans ((T.rechart_both R hu false).trans
    ((T.rechart_both R hu true).symm.trans ey))

/-- Disjoint source and target ranges in one witnessing version preclude
a physical conflict in every version of this entire restricted atom. -/
theorem clip_clear (R : H.InternalAt s j)
    (sep : ∀ x y (hx : V x) (hy : V y),
      H.coordinate j false x (sub x hx) ≠ H.coordinate j true y (sub y hy)) :
    ∀ s', ¬ (H.clip V conv sub).Internal s' := by
  intro s' h
  obtain ⟨k,a,b,x,y,hx,hy,e⟩ := ((H.clip V conv sub).internal_iff s').mp h
  have sig := (H.clip V conv sub).cell_unique ((H.clip_cell V conv sub x).mpr hx.1) hx
  subst s'
  have cx := sub x hx.1
  have cy := sub y hy.1
  have T := (H.internalAt_iff s k).mpr ⟨a,b,x,y,cx,cy,e⟩
  exact sep x y hx.1 hy.1 (H.coincidence R T cx cy e)

variable [Std.IsLinearOrder X]

theorem clip_full (full : H.FullLegs) : (H.clip V conv sub).FullLegs := by
  rintro r _ y _ ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩ a b
  have dx := (sub x hx).1
  have dz := (sub z hz).1
  obtain ⟨u,du,rfl⟩ := full r ⟨x,dx,rfl⟩ ⟨z,dz,rfl⟩ a b
  refine ⟨u,?_,rfl⟩
  rcases H.pair.order r with inc|dec
  · have reflect (p q : X) (hp : H.pair.dom p) (hq : H.pair.dom q)
        (le : H.pair.level r p ≤ H.pair.level r q) : p ≤ q := by
      rcases (Std.le_total : p ≤ q ∨ q ≤ p) with l|l
      · exact l
      · have eq := H.pair.inject r p q hp hq (Std.le_antisymm le (inc hq hp l))
        rw [eq]; exact Std.le_refl _
    exact conv hx hz (reflect _ _ dx du a) (reflect _ _ du dz b)
  · have reflect (p q : X) (hp : H.pair.dom p) (hq : H.pair.dom q)
        (le : H.pair.level r p ≤ H.pair.level r q) : q ≤ p := by
      rcases (Std.le_total : q ≤ p ∨ p ≤ q) with l|l
      · exact l
      · have eq := H.pair.inject r p q hp hq (Std.le_antisymm le (dec hp hq l))
        rw [eq]; exact Std.le_refl _
    exact conv hz hx (reflect _ _ du dz b) (reflect _ _ dx du a)

end MISR.Walk.Overlay.Pending
