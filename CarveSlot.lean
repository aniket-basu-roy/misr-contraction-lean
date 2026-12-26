module
public import PageTest
public import ExtraTrOrient
public import ExtraElectCost
@[expose] public section

namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Predecessor Lax610153Proofs Lax610153.Schedules
open Lax610153.Versions (Record)
open Lax610153.Bands Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153.Returns
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Overlay.Plan MISR.Walk.Overlay.Plan.Round MISR.Integration.RealPL
open MISR.Integration.Election
open scoped Classical

variable {B : Cell} {A : Source B} {k n l : ℕ} {J : Type}
    {r : Record A (m k) (s k)} {old : Tick → Option Tick}
    {G : ℕ → Space l old} {P : Plan J ℝ (m k) G}
    {R : Round P} {U : Displays P} {out : ℕ → Space n R.next}
    {v : Fin (m k)} {j : Fin n} {ι : Type}

def NewSlot (R : Round P) (U : Displays P) (out : ℕ → Space n R.next)
    (v : Fin (m k)) (j : Fin n) :=
  (∃ t, ((out v.val).rows j).dom t) ∧
  ∃ a : Label J (m k) l, (P.pending a.1).InternalAt a.2 v ∧ R.omitIndex a ≠ v ∧
    (out v.val).rows j = R.primitive v a ∧ (out v.val).cyclicWords j = R.table U v a

abbrev Slots (R : Round P) (U : Displays P) (out : ℕ → Space n R.next) :=
  {p : Fin (m k) × Fin n // NewSlot R U out p.1 p.2}

/-- The physical slot includes the birth chart even if the first-row
domain fails to contain a single complete coarse block. -/
structure FreshPage (R : Round P) (U : Displays P) (out : ℕ → Space n R.next)
    (v : Fin (m k)) (j : Fin n) where
  a : Label J (m k) l
  book : Book (m k) v.val ((out v.val).rows j)
  native : book.Native (out v.val) j
  graph : book.turn = ReturnAt P a
  born : R.Born U book
  mount : Mount book
  reading : R.Reading a v U book
  ends : HasEnds P a ((out v.val).rows j)
  d : BeforeTrim (s k) book
  pl : piecewise d.h
  exactGraph : d.Exact
  rows : LocalRows d.cycle

theorem new_page (pos : 0 < s k) (h : NewSlot R U out v j)
    (prior : ∀ x y, old x = some y → r.P x y)
    (fresh : ∀ i x, (P.pending i).pair.dom x →
      r.P ((P.pending i).pair.tip false x) ((P.pending i).pair.tip true x)) :
    Nonempty (FreshPage R U out v j) := by
  obtain ⟨live,a,hv,keep,rows,words⟩ := h
  obtain ⟨D,native,graph,_,_,born,⟨mt⟩,⟨read⟩⟩ := R.mounted_test a v hv U out keep j rows words
  have ends : HasEnds P a ((out v.val).rows j) := by
    rw [rows]
    exact primitive_ends R hv
  have cm := next_common R out prior fresh v
  obtain ⟨d,pl,eq,_⟩ := before_of_ends cm live (⟨0,pos⟩ : Fin (s k)) ends graph (fresh a.1)
  exact ⟨a,D,native,graph,born,mt,read,ends,d,pl,eq,d.regular cm live⟩

namespace FreshPage
variable (p : FreshPage R U out v j) {e : Tick × Tick}

theorem touch (t : p.book.turn e) : (out v.val).touches j e.1 := by
  obtain ⟨x,b,_,hx,eq⟩ := p.book.ends e t e.1 (.inl rfl)
  rw [← eq]
  exact ⟨_,_,((out v.val).rows j).last_le b,hx,rfl⟩

theorem clock (e : Tick × Tick) :
    ∃ z : ℝ, p.book.turn e → ∀ u : Fin (s k),
      p.d.h z ∈ block p.d.h p.d.num (s k) u z → Uncut p.d.cycle u e.1 e.2 := by
  by_cases g : p.book.turn e
  · obtain ⟨x,y,hx,hy,eq⟩ := p.ends.orient p.graph g
    refine ⟨((out v.val).rows j).level 0 x,fun _ u same => ?_⟩
    rcases eq with rfl|rfl
    · exact p.exactGraph.uncut u hx hy g same
    · exact p.exactGraph.uncut_rev u hx hy (p.graph.symm ▸ birth_reverse (p.graph ▸ g)) same
  · exact ⟨0,fun h => (g h).elim⟩

end FreshPage

end MISR.Integration.Destination.Native.Render
