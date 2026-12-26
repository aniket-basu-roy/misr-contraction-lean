module
public import WalkInterface
public import LiveRows
@[expose] public section

namespace MISR.Integration
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks
open Lax610153.Availability
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {B : Cell} {src : Lax610153.Predecessor.Source B}
    {N : Lax610153.Subdivision.Layout B} {G : Lax610153.Children.Family src N}
    {H : Lax610153.Transfer.Entry → Set ℝ}
    {J L : Lax610153.Transfer.Entry × Lax610153.Transfer.Entry → Set ℝ}
    {R V : Ranges} {M n : ℕ} {mate : Tick → Option Tick}
    {layers : ℕ → Layer ℝ (Set Cell) ℝ n mate}

noncomputable def fromChange (h : Bounded G H J L R V) : Transfer (Set Cell) ℝ where
  send := lookup (change G J R V)
  inj := fun x y z u v => h.transfer.2 z x y
    ((lookup_iff h.transfer _ _).mp u) ((lookup_iff h.transfer _ _).mp v)
  level := fun x y z w u v e => h.positions x z y w
    ((lookup_iff h.transfer _ _).mp u) ((lookup_iff h.transfer _ _).mp v) e

theorem change_iff (h : Bounded G H J L R V) (x y : Tick) :
    (fromChange h).send x = some y ↔ change G J R V x y := lookup_iff h.transfer x y

theorem transferred_binary (h : Bounded G H J L R V)
    (D : Catalog M layers) (E : D.EventsAt)
    (built : Staggered (Set Cell) ℝ M (oldOffers layers))
    (next : Tick → Option Tick) (U : Systems M) :
    LocalLift M (fromChange h).send (oldOffers layers) (D.result (fromChange h) E) ∧
    Lax610153.Availability.invariant 2 (readAt next U (D.result (fromChange h) E)) :=
  ⟨D.localLift _ E, binary_availability (D.staggered _ E built).invariant next U⟩

/-- Exactly the singleton offers belonging to the common pairing. -/
def keptPairs (P : Lax610153.Walks.System) (M : ℕ)
    (layers : ℕ → Layer ℝ (Set Cell) ℝ n mate) : Systems M :=
  fun v x y => P x y ∧ (layers v.val).offer [(x,y)]

theorem keptPaired {P : Lax610153.Walks.System} (h : Paired P) (v : Fin M) :
    Paired (keptPairs P M layers v) where
  reverse := by
    intro x y e
    exact ⟨h.reverse _ _ e.1, (layers v.val).reverse e.2⟩
  matching := ⟨fun x y z a b => h.matching.1 x y z a.1 b.1,
               fun x y z a b => h.matching.2 x y z a.1 b.1⟩
  different := fun x e => h.different x e.1

theorem layer_record {t : ℕ} (r : Lax610153.Versions.Record src M t) (hs : 0 < t)
    (built : Staggered (Set Cell) ℝ M (oldOffers layers)) :
    ∃ out : Lax610153.Versions.Record src M t,
      out.R = r.R ∧ out.D = r.D ∧ out.P = r.P ∧ out.U = keptPairs r.P M layers ∧
      out.X = readAt (lookup r.P) (keptPairs r.P M layers) (oldOffers layers) ∧
      Lax610153.Availability.invariant 2 out.X :=
  rebook r hs _ _ built.invariant (keptPaired r.pairs) (fun _ _ _ e => e.1) (fun _ _ _ e => e.2)

/-- The storage obligation is explicit. The output includes the Lax record
and the count of live primitive rows used in the recurrence. -/
theorem transfer_record {t p : ℕ} {next : Tick → Option Tick}
    {dst : Lax610153.Predecessor.Source B}
    (r : Lax610153.Versions.Record dst M t) (hs : 0 < t)
    (h : Bounded G H J L R r.R)
    (D : Catalog M layers) (E : D.EventsAt)
    (built : Staggered (Set Cell) ℝ M (oldOffers layers))
    (out : ℕ → Layer ℝ (Set Cell) ℝ p next) (storage : D.Packed (fromChange h) E out)
    (books : Catalog M out) :
    primitiveRows M out ≤ 2^(M-1) * Plan.Round.total M out ∧
    ∃ dest : Lax610153.Versions.Record dst M t,
      dest.R = r.R ∧ dest.D = r.D ∧ dest.P = r.P ∧ dest.U = keptPairs r.P M out ∧
      dest.X = readAt (lookup r.P) (keptPairs r.P M out) (oldOffers out) ∧
      Lax610153.Availability.invariant 2 dest.X := by
  have post := D.packed_staggered _ E out storage built
  exact ⟨rows_cap books post, layer_record r hs post⟩

end MISR.Integration
