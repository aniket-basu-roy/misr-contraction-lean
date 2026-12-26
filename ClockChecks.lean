module
public import OpenedDestination
public import Example
@[expose] public section

namespace MISR.Integration.Destination
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {n m s : ℕ} {mate : Tick → Option Tick}
    {L : ℕ → Space n mate} {M : Fin m → Family s}

/-- The time coordinates used by the ring compiler suffice. A catalog
already stores the permission tables. Only position and turn identification
are needed from the source geometry. -/
def catalogRows (books : Catalog m L)
    (slot : ∀ v : Fin m, ∀ C ∈ (M v).rings, Live (L v.val))
    (length : ∀ v C hc, ((L v.val).rows (slot v C hc).val).d+1 = C.len)
    (place : ∀ v C hc, ∀ x ∈ C.base,
      let S := (L v.val).rows (slot v C hc).val
      S.dom (time x) ∧ ∀ j ≤ S.d, S.entry (time x) j = other (C.row j x))
    (turn : ∀ v C hc, ∀ x ∈ C.base, ∀ y ∈ C.base, time y = C.h (time x) →
      (books.book v (slot v C hc)).turn
        (C.row ((L v.val).rows (slot v C hc).val).d x,other (C.row 0 y))) :
    NativeRows L M := by
  intro v C hc
  exact ⟨(slot v C hc).val,books.book v (slot v C hc),books.stored v (slot v C hc),
    time,length v C hc,fun x hx => (place v C hc x hx).1,
    fun x hx j hj => (place v C hc x hx).2 j (by have := length v C hc; omega),
    turn v C hc⟩

/-- A two-jump boundary violation precludes any compatible system of
cursors for this uncut edge relation. No choice of display can repair it. -/
theorem noCursorAcrossCut {i : ℕ} {C : Cycle s} (a : RowChart m i (L i) C)
    (T : Transfer (Set Cell) ℝ) (Q : Opened.Run a.book.system) (two : Q.n = 2)
    {j : ℕ} (land : Q.point 1 = (a.book.system.grid Q.b).z j)
    (k : ℕ) (hk : k < (a.book.system.family Q.b).size)
    (rank : (a.book.system.family Q.b).atIdx k = i)
    {w : Word Tick} (sw : Switches flip w) (carry : Carries T.send Q.path w)
    (P : Lax610153.Walks.System) (whole : ∀ e ∈ Q.path, P e.1 e.2)
    (cut : j % (a.book.system.family Q.b).size = k ∨
       (j+1) % (a.book.system.family Q.b).size = k) :
    ¬ Nonempty (a.Cursors P) := by
  rintro ⟨c⟩
  obtain ⟨_,f,g⟩ := (a.atBoundary T Q two land k hk rank sw carry).mp
    (c.test T sw carry whole)
  exact cut.elim f g

namespace Regression
open MISR.Walk.Opened MISR.Walk.Opened.Test

/-- Arithmetic test with six versions and three maximizers. The quotient
used in the upstream moving-block test (shift zero, s = 36) agrees on
all three cells of the orbit. Native permissions differ in versions 1
and 2, even though both are non-omitting maximizers. This is a clock
test, not a construction of a complete upstream panel hierarchy. -/
theorem endpointRegression :
    ((2 : ℤ) / 36 = 3 / 36 ∧ (3 : ℤ) / 36 = 4 / 36) ∧
    zone 3 1 2 ≠ zone 3 1 4 ∧ zone 3 2 2 = zone 3 2 4 ∧
    hits flagged word = 2 ∧
    ¬ clipOffers T strip.offers 1 Test.destination ∧
    clipOffers T strip.offers 2 Test.destination ∧
    (∀ i, ¬ clipOffers openT strip.offers i Test.destination) := by
  refine ⟨by decide,by decide +kernel,by decide +kernel,two_returns,?_,?_,deleted⟩
  · exact fun h => (by decide : 1 ≠ 2) ((transferred_iff 1).mp h)
  · exact (transferred_iff 2).mpr rfl

end Regression
end MISR.Integration.Destination
