module
public import DecisionCells

/-! # Recover the exact decisions from two labels per nonempty cell -/
@[expose] public section
namespace MISR.Walk.Overlay.Plan.DecisionData
open Priority
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}

variable [Std.IsLinearOrder X] (D : DecisionData B)
    {k : B.Key} {x : X}

/-- The label is the original residual atom and the leg at which it
is encountered. No index of a neighboring decision cell is stored. -/
def Seen (k : B.Key) (r : Bool) (b : B.Leg) :=
  ∃ t, D.cell k t ∧ Leg.Visit D.pos (B:=B) (k.1,r) b t

noncomputable def label (k : B.Key) (r : Bool) : Option B.Leg := by
  classical
  exact if h : ∃ b, D.Seen k r b then some (Classical.choose h) else none

theorem seen_iff (hx : D.cell k x) (r : Bool) (b : B.Leg) :
    D.Seen k r b ↔ Leg.Visit D.pos (B:=B) (k.1,r) b x := by
  constructor
  · rintro ⟨_,ht,h⟩
    exact (D.constant ht hx r b).mp h
  · exact fun h => ⟨x,hx,h⟩

theorem label_iff (hx : D.cell k x) (r : Bool) (b : B.Leg) :
    D.label k r = some b ↔ Leg.Visit D.pos (B:=B) (k.1,r) b x := by
  classical
  unfold label
  split
  · next h =>
    have e := (D.seen_iff hx r _).mp (Classical.choose_spec h)
    constructor
    · intro eq
      exact (Option.some.inj eq) ▸ e
    · exact fun g => congrArg some (Leg.visit_unique D.pos e g)
  · next h =>
    exact ⟨by intro g; contradiction, fun v => (h ⟨b,(D.seen_iff hx r b).mpr v⟩).elim⟩

theorem facing (W : Policy J X m N) (p : B.Point) (r : Bool) (a : B.Atom) :
    Faces W p r a ↔ ∃ s, D.label (D.key p) r = some (a,s) := by
  rw [Leg.faces_iff D.pos]
  exact exists_congr fun s => (D.label_iff (D.owns p) r (a,s)).symm

theorem absent (W : Policy J X m N) (p : B.Point) (r : Bool) :
    D.label (D.key p) r = none ↔ ∀ a, ¬ Faces W p r a := by
  constructor
  · intro eq a h
    obtain ⟨s,g⟩ := (D.facing W p r a).mp h
    rw [eq] at g
    contradiction
  · intro h
    cases eq : D.label (D.key p) r with
    | none => rfl
    | some b => exact (h b.1 ((D.facing W p r b.1).mpr ⟨b.2,eq⟩)).elim

def competitors (k : B.Key) (a : B.Atom) :=
  ∃ r s, D.label k r = some (a,s)

theorem rival_eq (W : Policy J X m N) (p : B.Point) :
    Rival W p = D.competitors (D.key p) :=
  funext fun a => propext (exists_congr (fun r => D.facing W p r a))

theorem physical_eq (W : Policy J X m N) (C : Loops P X m) (p : B.Point) :
    PhysicalRival W C p = D.competitors (D.key p) :=
  (physical_rival W C p).trans (D.rival_eq W p)

/-- Compare against both original labels, including any losing neighbor. -/
def Accept (π : List B.Atom) (k : B.Key) :=
  ∀ r b, D.label k r = some b → Before π k.1 b.1

theorem accept_iff (π : List B.Atom) (k : B.Key) :
    D.Accept π k ↔ Wins π k.1 (D.competitors k) := by
  constructor
  · rintro f a ⟨r,s,h⟩
    exact f r (a,s) h
  · rintro f r ⟨a,s⟩ h
    exact f a ⟨r,s,h⟩

theorem selected (W : Policy J X m N) (π : List B.Atom) (p : B.Point) :
    Selected W π p ↔ D.Accept π (D.key p) := by
  rw [Selected,D.rival_eq,D.accept_iff]
  rfl

theorem physical (W : Policy J X m N) (C : Loops P X m) (π : List B.Atom) (p : B.Point) :
    Wins π p.atom (PhysicalRival W C p) ↔ D.Accept π (D.key p) := by
  rw [D.physical_eq,D.accept_iff]
  rfl

theorem uniform {p q : B.Point} (eq : D.key p = D.key q)
    (W : Policy J X m N) (π : List B.Atom) :
    Selected W π p ↔ Selected W π q := by rw [D.selected,D.selected,eq]

/-- Output each nonempty decision cell as a full restriction of its
old pending map. No further cut is needed to read the two labels. -/
noncomputable def piece (k : B.Key) : Pending X m L :=
  k.1.piece.clip (s:=k.1.parent.2) (D.cell k) (D.convex k)
    (fun _ h => k.1.cell h.1)

theorem piece_dom (k : B.Key) (t : X) :
    (D.piece k).pair.dom t ↔ D.cell k t := Iff.rfl

theorem piece_full (k : B.Key) : (D.piece k).FullLegs :=
  k.1.piece.clip_full (s:=k.1.parent.2) (D.cell k) (D.convex k)
    (fun _ h => k.1.cell h.1) (D.full k.1)

theorem piece_tip (k : B.Key) (r : Bool) (t : X) :
    (D.piece k).pair.tip r t = k.1.piece.pair.tip r t := rfl

theorem piece_unique {k h : B.Key} {r s : Bool} {t u : X}
    (ht : (D.piece k).pair.dom t) (hu : (D.piece h).pair.dom u)
    (eq : (D.piece k).pair.tip r t = (D.piece h).pair.tip s u) :
    k = h ∧ r = s ∧ t = u := by
  have d := (D.piece_dom k t).mp ht
  have f := (D.piece_dom h u).mp hu
  obtain ⟨a,b⟩ := Leg.tip_injective (B:=B) (a:=(k.1,r)) (b:=(h.1,s)) d.1 f.1 eq
  have same : k.1 = h.1 := congrArg (fun w : B.Leg => w.1) a
  exact ⟨Prod.ext same (by rw [← d.2,← f.2,same,b]),congrArg Prod.snd a,b⟩

/-- Omission indices are fixed even before the decision refinement. -/
noncomputable def omitAt (k : B.Key) (r : Bool) :=
  Leg.winner (B:=B) (k.1,r) D.pos

theorem omission (hx : D.cell k x) (r : Bool) :
    k.1.piece.best x r (D.omitAt k r) ∧
      ∀ j, k.1.piece.best x r j → D.omitAt k r ≤ j := by
  let e : B.Leg := (k.1,r)
  refine ⟨e.best D.pos hx.1,?_⟩
  intro j h
  have sup := (k.1.piece.best_iff (k.1.cell hx.1) r j).mp h
  exact (e.winner_spec D.pos).2 j (Nat.le_antisymm
    ((e.winner_spec D.pos).1 j) (sup (D.omitAt k r)))

end MISR.Walk.Overlay.Plan.DecisionData
