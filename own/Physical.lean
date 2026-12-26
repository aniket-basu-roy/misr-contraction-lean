module
public import Competition

/-! # Physical incidence graph, before any contraction of row lists

An old step uses two consecutive rows at the same parameter. An
interior step is exactly one scheduled physical pair. The cyclic
relation can be arbitrary on old cyclic vertices. This is component
connectivity, independent of the permissions on words at cyclic strips.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Plan
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}

abbrev Loops (P X : Type) (m : Nat) := Fin m → Copy P X → Copy P X → Prop

inductive Physical (B : Plan J X m L) (W : Policy J X m N)
    (C : Loops P X m) (k : Fin m) : Copy P X → Copy P X → Prop where
  | stay (x) : Physical B W C k x x
  | port {x y : Copy P X} : (L k.val).covered x.1 → x.1 = y.1 → Physical B W C k x y
  | step (v : Fin N) (t : X) (i : Nat) (dom : ((L k.val).rows v).dom t)
      (ok : i < ((L k.val).rows v).d) :
      Physical B W C k (flip (((L k.val).rows v).entry t i)) (((L k.val).rows v).entry t (i+1))
  | loop {x y} : Cyclic (L k.val) x → Cyclic (L k.val) y → C k x y → Physical B W C k x y
  | add {a x y} : B.Link W k a x y → Physical B W C k x y
  | rev {x y} : Physical B W C k x y → Physical B W C k y x
  | trans {x y z} : Physical B W C k x y → Physical B W C k y z → Physical B W C k x z

variable {a : Label J m N} {W : Policy J X m N} {C : Loops P X m}
    {k : Fin m} {z w : Copy P X}

/-- Both orientations of each step really are present in the old matching. -/
theorem step_matches (k : Fin m) (v : Fin N) (t : X) (i : Nat)
    (dom : ((L k.val).rows v).dom t) (ok : i < ((L k.val).rows v).d) :
    let D := ((L k.val).rows v).entry t
    mate (flip (D i)) = some (D (i+1)) ∧ mate (D (i+1)) = some (flip (D i)) :=
  (L k.val).links v t dom i ok

theorem Physical.reach (h : B.Physical W C k z w) : B.Reach W k z w := by
  induction h with
  | stay => exact .stay _
  | port cov e =>
    obtain ⟨v,i,t,a⟩ := cov
    exact .old ⟨v,i,i,t,a,by rw [← e]; exact a⟩
  | step v t i d hi =>
    exact .old ⟨v,i,i+1,t,⟨Nat.le_of_lt hi,d,rfl⟩,⟨hi,d,rfl⟩⟩
  | loop a b _ => exact .cycle a b
  | add e => exact .add e
  | rev _ g => exact g.symm
  | trans _ _ h g => exact h.trans g

theorem Physical.to_row {v : Fin N} {t : X} {i : Nat}
    (h : (L k.val).rowAt v i t z.1) :
    B.Physical W C k (((L k.val).rows v).entry t 0) z := by
  induction i generalizing z with
  | zero => exact .port ⟨v,0,t,h.1,h.2.1,rfl⟩ h.2.2
  | succ i ih =>
    have d := h.2.1
    have f := ih (z:=flip (((L k.val).rows v).entry t i)) ⟨Nat.le_of_lt h.1,d,rfl⟩
    exact (f.trans (.step v t i d h.1)).trans (.port ⟨v,i+1,t,h.1,d,rfl⟩ h.2.2)

theorem Physical.primitive (h : (L k.val).Together z w) :
    B.Physical W C k z w := by
  obtain ⟨v,i,j,t,h,g⟩ := h
  exact (Physical.to_row (B:=B) (k:=k) (z:=z) (W:=W) (C:=C) h).rev.trans
    (Physical.to_row (k:=k) g)

/-- Exactness of the component abstraction whenever old cyclic vertices
are inaccessible. This condition is proved below in both relevant cases. -/
theorem Reach.expand (h : B.Reach W k z w)
    (safe : ∀ y, B.Reach W k z y → ¬ Cyclic (L k.val) y) :
    B.Physical W C k z w := by
  induction h with
  | stay => exact .stay _
  | old e => exact Physical.primitive e
  | cycle e _ => exact (safe _ (.stay _) e).elim
  | add e => exact .add e
  | trans e _ f g => exact (f safe).trans (g fun y h => safe y (e.trans h))

theorem Support.physical (h : B.Support k a z) :
    B.Physical W C k z w ↔ B.Reach W k z w :=
  ⟨Physical.reach, fun e => e.expand (fun _ g => (g.localize h).1.open_path)⟩

theorem Support.alone (h : B.Support k a z) :
    B.Physical W C k z w ↔ B.Physical (Only W a) C k z w :=
  h.physical.trans (h.isolated.trans h.physical.symm)

theorem Point.physical (p : B.Point) (r : Bool) :
    B.Physical W C k (p.tip r) w ↔ (L k.val).Together (p.tip r) w :=
  ⟨fun e => (p.unchanged r k W w).mp e.reach,Physical.primitive⟩

/-- Compute the post-update competing atoms directly using elementary
physical steps and compare to the relation used in the counting proof. -/
def PhysicalRival (W : Policy J X m N) (C : Loops P X m) (p : B.Point) (b : B.Atom) :=
  ∃ (d : B.Point) (r s : Bool) (k : Fin m), d.atom = b ∧
    p.tip r ≠ d.tip s ∧ B.Physical W C k (p.tip r) (d.tip s)

theorem physical_rival (W : Policy J X m N) (C : Loops P X m) (p : B.Point) :
    PhysicalRival W C p = Rival W p := by
  funext b
  apply propext
  constructor
  · rintro ⟨d,r,s,j,e,ne,h⟩
    exact ⟨r,d,s,j,e,p.end_after W j r,d.end_after W j s,ne,h.reach⟩
  · rintro ⟨r,d,s,j,e,h⟩
    exact ⟨d,r,s,j,e,h.2.2.1,Physical.primitive (opposite_iff.mp h).together⟩

end MISR.Walk.Overlay.Plan
