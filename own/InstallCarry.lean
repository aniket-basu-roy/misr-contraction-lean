module
public import InstallMate
public import InstallPad

/-! # The globally pending maps after installation

Exactly the losing keys are kept, one whole parameter interval per key.
The old PairMap is copied without taking preimages of any new strip
boundary. The new overlay may assign different slots within this one map.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round

open scoped Classical
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
    (R : Round B) [Std.IsLinearOrder X]

noncomputable def losses : List B.Key :=
  R.D.keys.filter fun q => decide (¬ R.D.Accept R.π q)

theorem mem_losses (q : B.Key) : q ∈ R.losses ↔ q ∈ R.D.keys ∧ ¬ R.D.Accept R.π q := by
  simp [losses]

theorem losses_bound : R.losses.length ≤ R.D.keys.length := List.length_filter_le ..

theorem losses_nodup : R.losses.Nodup := R.D.nodup.sublist List.filter_sublist

abbrev Loss := {q // q ∈ R.losses}

variable {M : Nat} (out : Nat → Layer X P X M R.next)
    (cover : ∀ k : Fin m, ∀ v, (out k.val).covered v ↔ (L k.val).covered v)
    (safe : ∀ (p : B.Point) r (k : Fin m), (out k.val).pathOnly (p.tip r).1)

noncomputable def carry (q : R.Loss) : Pending X m out where
  pair := (R.D.piece q.val).pair
  free := fun t ht r => R.lost_free ((R.D.piece_dom q.val t).mp ht)
    ((R.mem_losses q.val).mp q.property).2 r
  covered := fun t ht r j hj => (cover ⟨j,hj⟩ _).mpr ((R.D.piece q.val).covered t ht r j hj)
  path := fun t ht r j hj =>
    safe ⟨q.val.1,t,((R.D.piece_dom q.val t).mp ht).1⟩ r ⟨j,hj⟩

theorem carry_dom (q : R.Loss) (t : X) :
    (R.carry out cover safe q).pair.dom t ↔ R.D.cell q.val t := Iff.rfl

theorem carry_tip (q : R.Loss) (r : Bool) (t : X) :
    (R.carry out cover safe q).pair.tip r t = q.val.1.piece.pair.tip r t := rfl

theorem carry_live (q : R.Loss) : ∃ t, (R.carry out cover safe q).pair.dom t :=
  (R.D.mem_keys q.val).mp ((R.mem_losses q.val).mp q.property).1

theorem carry_full (q : R.Loss) : (R.carry out cover safe q).FullLegs :=
  R.D.piece_full q.val

/-- Every carried tip keeps its parent pending-map coordinates. -/
theorem carry_origin (q : R.Loss) (t : X) (h : (R.carry out cover safe q).pair.dom t)
    (r : Bool) : (R.carry out cover safe q).pair.tip r t =
      (B.pending q.val.1.parent.1).pair.tip r t :=
  (Point.origin (B:=B) ⟨q.val.1,t,((R.carry_dom out cover safe q t).mp h).1⟩).2 r |>.1

theorem carry_injective (q w : R.Loss) (r s : Bool) (x y : X)
    (hx : (R.carry out cover safe q).pair.dom x) (hy : (R.carry out cover safe w).pair.dom y)
    (eq : (R.carry out cover safe q).pair.tip r x = (R.carry out cover safe w).pair.tip s y) :
    q = w ∧ r = s ∧ x = y := by
  obtain ⟨same,legs,coords⟩ := R.D.piece_unique (k:=q.val) (h:=w.val)
    (r:=r) (s:=s) (t:=x) (u:=y) hx hy eq
  exact ⟨Subtype.ext same,legs,coords⟩

theorem carry_matching (q w : R.Loss) (r s : Bool) (x y : X)
    (hx : (R.carry out cover safe q).pair.dom x) (hy : (R.carry out cover safe w).pair.dom y)
    (eq : (R.carry out cover safe q).pair.tip r x = (R.carry out cover safe w).pair.tip s y) :
    q = w ∧ r = s := by
  obtain ⟨same,legs,_⟩ := R.carry_injective out cover safe q w r s x y hx hy eq
  exact ⟨same,legs⟩

/-- A residual copy occurs in the next population precisely when its
pair lost. Either leg, at any coordinate, suffices for this test. -/
theorem carry_iff (W : Policy J X m N) (p : B.Point) (r : Bool) :
    (∃ (q : R.Loss) (s : Bool) (t : X), (R.carry out cover safe q).pair.dom t ∧
      (R.carry out cover safe q).pair.tip s t = p.tip r) ↔ ¬ Selected W R.π p := by
  rw [R.D.selected]
  constructor
  · rintro ⟨q,s,t,h,eq⟩
    let d : B.Point := ⟨q.val.1,t,((R.carry_dom out cover safe q t).mp h).1⟩
    have same : d = p := (Point.unique (p:=d) (d:=p) (r:=s) (q:=r) eq).1
    subst p
    rw [R.D.unique d (k:=q.val) rfl ((R.carry_dom out cover safe q t).mp h)]
    exact ((R.mem_losses q.val).mp q.property).2
  · intro h
    have lost := (R.mem_losses _).mpr ⟨R.D.listed p,h⟩
    exact ⟨⟨_,lost⟩,r,p.t,R.D.owns p,rfl⟩

/-- The next slot signature is unique pointwise. No constancy throughout
a losing interval enters this round's obligations. -/
theorem carry_overlay (q : R.Loss) (t : X) (h : (R.carry out cover safe q).pair.dom t) :
    ∃ s, (R.carry out cover safe q).cell s t ∧
      ∀ u, (R.carry out cover safe q).cell u t → u = s := by
  obtain ⟨s,hs⟩ := (R.carry out cover safe q).exists_cell h
  exact ⟨s,hs,fun _ hu => (R.carry out cover safe q).cell_unique hu hs⟩

def CarryValid : Prop :=
  R.losses.Nodup ∧ R.losses.length ≤ R.D.keys.length ∧
  (∀ q, q ∈ R.losses ↔ q ∈ R.D.keys ∧ ¬ R.D.Accept R.π q) ∧
  (∀ q : R.Loss, (∃ t, (R.carry out cover safe q).pair.dom t) ∧
    (R.carry out cover safe q).FullLegs ∧
    (R.carry out cover safe q).pair = (R.D.piece q.val).pair ∧
    (∀ t, (R.carry out cover safe q).pair.dom t ↔ R.D.cell q.val t) ∧
    (∀ r t, (R.carry out cover safe q).pair.tip r t = q.val.1.piece.pair.tip r t) ∧
    (∀ t, (R.carry out cover safe q).pair.dom t → ∀ r,
      (R.carry out cover safe q).pair.tip r t = (B.pending q.val.1.parent.1).pair.tip r t) ∧
    (∀ t, (R.carry out cover safe q).pair.dom t → ∃ s,
      (R.carry out cover safe q).cell s t ∧ ∀ u, (R.carry out cover safe q).cell u t → u = s)) ∧
  (∀ (q w : R.Loss) r s x y,
    (R.carry out cover safe q).pair.dom x → (R.carry out cover safe w).pair.dom y →
    (R.carry out cover safe q).pair.tip r x = (R.carry out cover safe w).pair.tip s y →
    q = w ∧ r = s ∧ x = y) ∧
  (∀ (W : Policy J X m N) (p : B.Point) (r : Bool),
    (∃ (q : R.Loss) (s : Bool) (t : X), (R.carry out cover safe q).pair.dom t ∧
      (R.carry out cover safe q).pair.tip s t = p.tip r) ↔ ¬ Selected W R.π p)

theorem carry_valid : R.CarryValid out cover safe :=
  ⟨R.losses_nodup,R.losses_bound,R.mem_losses,fun q =>
    ⟨R.carry_live out cover safe q,R.carry_full out cover safe q,rfl,
      R.carry_dom out cover safe q,R.carry_tip out cover safe q,R.carry_origin out cover safe q,
      R.carry_overlay out cover safe q⟩,
    R.carry_injective out cover safe,R.carry_iff out cover safe⟩

end MISR.Walk.Overlay.Plan.Round
