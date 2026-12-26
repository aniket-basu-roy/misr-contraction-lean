module
public import CyclicArrival

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}
variable [LE X] [LT X] {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {G : Layer X P X N mate} {s : Fin N} {i : Nat}

variable {L : Nat → Layer X P X N mate}

def noCycles (none : ∀ k : Fin m, Live (L k.val) → False) : Catalog m L where
  book k r := False.elim (none k r)
  stored k r := False.elim (none k r)

open Lean.Grind
variable [Std.IsLinearOrder X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]

theorem Catalog.staggered (C : Catalog m L) (T : Transfer P X) (E : C.EventsAt)
    (old : Staggered P X m (oldOffers L)) :
    Staggered P X m (C.result T E) :=
  .transfer old T.inj (C.localLift T E)

theorem Catalog.packed_staggered (C : Catalog m L) (T : Transfer P X) (E : C.EventsAt)
    {M : Nat} {next : Copy P X → Option (Copy P X)} (out : Nat → Layer X P X M next)
    (rows : C.Packed T E out) (old : Staggered P X m (oldOffers L)) :
    Staggered P X m (oldOffers out) :=
  .transfer old T.inj (C.packed_lift T E out rows)


end MISR.Walk.Overlay.Cyclic

namespace MISR.Walk.Overlay.Plan.Round
open Marked Opened Cyclic Lean.Grind
variable {J X P : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
    (R : Round B) (U : Displays B)

/-- A single installation with its inherited books works for all common
copy transfers and event sets. No old word is given to the transfer.
All nonempty witnesses of one word share one lift. -/
theorem rebuild_transfer (old : Catalog m L) (hi : Invariant m (oldOffers L)) :
    ∃ M, ∃ out : Nat → Layer X P X M R.next, ∃ C : Catalog m out,
      R.Installed (R.table U) out ∧ Invariant m (oldOffers out) ∧
      ∀ (T : Transfer P X) (E : C.EventsAt),
        let post := C.result T E
        LocalLift m T.send (oldOffers out) post ∧ Invariant m post ∧
        (∀ w, 0 < w.length → (∃ i, i < m ∧ post i w) →
          ∃ u, Carries T.send u w ∧ u.length = w.length ∧
            (∀ v, Carries T.send v w → v = u) ∧
            ∀ i, i < m → post i w → oldOffers out i u) ∧
        (∀ w, 2 ≤ hits (T.painted R.flag) w → (∃ i, i < m ∧ post i w) →
          ∃ u a base l, Carries T.send u w ∧
            FixedBlockData m (oldOffers L) (oldOffers out) R.flag u base (winners B a) l ∧
            FixedBlockData m (oldOffers L) post (T.painted R.flag) w base (winners B a) l) := by
  obtain ⟨M,out,h⟩ := R.install (R.table U)
  obtain ⟨C⟩ := R.after_rebuild U out h.1 old
  have ih := R.simultaneous U out h.1 hi
  refine ⟨M,out,C,h,ih,?_⟩
  intro T E post
  refine ⟨C.localLift T E,C.invariant T E ih,fun _ => C.simultaneous T E,?_⟩
  intro w many seen
  obtain ⟨u,a,base,l,c,_,_,p,q⟩ := R.origin_after_transfer U out h.1 C T E many seen
  exact ⟨u,a,base,l,c,p,q⟩

end MISR.Walk.Overlay.Plan.Round
