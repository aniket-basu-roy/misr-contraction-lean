module
public import CutBudget
@[expose] public section

namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (Ready protectedPairs)
open Lax610153.Subdivision Lax610153.Transfer Lax610153.CycleDivision
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {s n m i : ℕ} {mate : Tick → Option Tick}
    {L : Space n mate} {M : Family s} {F : Lax610153.Walks.System}
    {p : Slice s} {chart : RowChart m i L p.1}

/-- No preassigned index or compatible suffixes are needed to
identify native losses in a collection of uncut orbit charts. -/
theorem trackedBy {rows : Rows m i L M} {x y : Tick} {P : Versions m} {label : ℕ}
    (edge : moved F (protectedPairs M) x y)
    (maps : ∀ p : Slice s, ∀ hc : p.1 ∈ M.rings, Moving p → ¬Gap F p →
      ∀ a b, F a x → F b y → piece p a b →
      let c := rows p.1 hc
      c.book.F (a,b) = true →
      ∃ g : OrbitChart p c, c.book.system.family g.b = P ∧ c.book.system.label (a,b) = label) :
    Tracked rows F x y P label := by
  refine ⟨edge,?_⟩
  intro p hc moving ng a b h g e _c hot
  obtain ⟨C,eq,number⟩ := maps p hc moving ng a b h g e hot
  obtain ⟨o,id,_,_⟩ := C.build
  exact ⟨o,by rw [id]; exact eq,number⟩

theorem OrbitChart.endpoint (c : OrbitChart p chart) :
    ∃ o : Origin p chart, o.b = c.b ∧ o.rank = c.rank ∧
      ∀ t ∈ p.2, ∀ j, c.coord t = (chart.book.system.grid c.b).z j →
        o.idx t = j ∧ o.group t = Opened.zone (chart.book.system.family c.b).size c.rank j := by
  obtain ⟨o,b,r,h⟩ := c.build
  refine ⟨o,b,r,?_⟩
  intro t ht j land
  have eq : o.idx t = j :=
    (chart.book.system.grid c.b).owner_unique (h t ht)
      (by rw [land]; exact (chart.book.system.grid c.b).endpoint _)
  exact ⟨eq,by rw [Origin.group,b,r,eq]⟩

section
variable {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
    {k q b z : ℕ} {r : Record A (MISR.Integration.m k) (MISR.Integration.s k)}
    {u : Record T (MISR.Integration.m k) (MISR.Integration.s k)}
    {Layers : ℕ → Space n mate} {C : Family (MISR.Integration.s k)}
    {v : Fin (MISR.Integration.m k)}
    {rows : Rows (MISR.Integration.m k) v.val (Layers v.val) C}
    {h : Bounded G H J K r.R u.R}
    {Y : Space (capacity k q b) (priorMate r (change G J r.R u.R))}
    {D : Set (Slice (MISR.Integration.s k))}
    {Z : Split (change G J r.R u.R) D}
    {div : Division C.rings (change G J r.R u.R) D}

/-- Neither a neighbouring tile nor a saved cyclic table can restore a
deleted edge. This equivalence is about the actual encoded layer. -/
theorem exactOpened (bd : Bounded G H J K r.R u.R) (ready : Ready r C z)
    (pairs : ∀ x y, Y.offer [(x,y)] ↔ protectedPairs (Z.next C) x y)
    (p : Slice (MISR.Integration.s k)) (hp : p ∈ openedSet (change G J r.R u.R) D)
    {a b' x y : Tick} (ax : change G J r.R u.R a x) (by' : change G J r.R u.R b' y)
    (e : piece p a b') (division : Division C.rings (change G J r.R u.R) D) :
    Y.offer [(x,y)] ↔ kept p (Z.cell p) a b' := by
  rw [pairs]
  constructor
  · rintro (⟨f,g,hf,hg,fg⟩ | ⟨R,hR,t,_,edge⟩)
    · have fa := bd.transfer.2 _ _ _ hf ax
      have gb := bd.transfer.2 _ _ _ hg by'
      subst f g
      exact localEdges division Z ready hp e fg
    · have off := frozen_away (E := fun _ _ => False) ready division bd.positions
        (fun _ _ _ _ e => e.elim id id) (a:=x) (b:=y)
        (.inl ⟨a,b',ax,by',.inr ⟨p,hp,e⟩⟩)
      exact (off ⟨R,hR,edge_position (edges_weaken (fun _ ht => ht.1) edge)⟩).elim
  · exact fun g => .inl ⟨a,b',ax,by',.inr ⟨p,hp,g⟩⟩

theorem Realized.exact (out : Realized h v Layers C rows q b Y) (ready : Ready r C z) :
    let F := change G J r.R u.R
    ∃ D, ∃ Z : Split F D, ∃ div : Division C.rings F D, Classified F D ∧ Fitted rows div Z ∧
    (∀ p ∈ openedSet F D, ∀ a b x y, F a x → F b y → piece p a b →
      (Y.offer [(x,y)] ↔ kept p (Z.cell p) a b)) ∧
    (∀ x y, protectedPairs (transported C F D) x y →
      ¬moved F (protectedPairs C) x y → Y.offer [(x,y)]) := by
  obtain ⟨D,Z,div,why,fit,_,pairs,_⟩ := out.source
  exact ⟨D,Z,div,why,fit,fun p hp _ _ _ _ ax by' e =>
    exactOpened h ready pairs p hp ax by' e div,
    fun x y e ng => (pairs x y).mpr (.inl (exposedSave why fit e h.transfer ng))⟩
end

namespace Regression
open MISR.Walk.Opened MISR.Walk.Opened.Test

/-- One coarse cell, two staggered decisions. The first arrow survives
in both active versions. The second is charged only to version 1. -/
theorem endpoint :
    ((2 : ℤ)/36 = 3/36 ∧ (3 : ℤ)/36 = 4/36) ∧
    zone 3 1 2 = zone 3 1 3 ∧ zone 3 1 3 ≠ zone 3 1 4 ∧
    zone 3 2 2 = zone 3 2 3 ∧ zone 3 2 3 = zone 3 2 4 ∧
    strip.label (slot 3 true,slot 4 false) % P.size = 1 ∧
    strip.label (slot 4 false,slot 3 true) % P.size = 1 ∧
    strip.offers 2 word ∧ strip.offers 2 (back word) := by
  have reverse : strip.label (slot 4 false,slot 3 true) = strip.label (slot 3 true,slot 4 false) :=
    max_comm _ _
  rw [reverse,labels.2]
  exact ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide,by decide,word_offered,two true,allowed true,cropped_back⟩

end Regression
end MISR.Integration.Destination.Native
