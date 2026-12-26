module
public import CutIdentity
@[expose] public section

namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (protectedPairs)
open Lax610153.Subdivision Lax610153.Transfer Lax610153.CycleDivision
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {s n m i : ℕ} {mate : Tick → Option Tick}
    {L : Space n mate} {M : Family s} {D : Set (Slice s)}
    {F : Lax610153.Walks.System} {x y : Tick}

theorem gapSave {rows : Rows m i L M} {div : Division M.rings F D} {Z : Split F D}
    (fit : Fitted rows div Z) {p : Slice s} (hp : p ∈ openedSet F D)
    (gap : Gap F p) (edge : moved F (piece p) x y) : (Z.next M).path x y := by
  obtain ⟨a,b,ax,by',e⟩ := edge
  have saves := (fit p hp).resolve_right (fun g => g.1 gap)
  exact ⟨a,b,ax,by',.inr ⟨p,hp,saves.2 _ _ e⟩⟩

theorem exposedSave {rows : Rows m i L M} {div : Division M.rings F D} {Z : Split F D}
    (why : Classified F D) (fit : Fitted rows div Z)
    (edge : protectedPairs (transported M F D) x y)
    (mf : Lax610153.Copies.PartialMatching F) (new : ¬moved F (protectedPairs M) x y) : (Z.next M).path x y := by
  obtain ⟨p,hp,e⟩ := ((protected_iff div mf x y).mp edge).resolve_left new
  exact gapSave fit hp (movedGap div why hp e new) e

/-- Precise list of the only possible deletions, including the case
where no native moving record exists. -/
theorem deletion {rows : Rows m i L M} {div : Division M.rings F D} {Z : Split F D}
    (why : Classified F D) (fit : Fitted rows div Z) (mf : Lax610153.Copies.PartialMatching F)
    (edge : moved F (protectedPairs M) x y) (lost : ¬protectedPairs (Z.next M) x y) :
    ∃ p, ∃ hp : p ∈ openedSet F D, Moving p ∧ ¬Gap F p ∧
      ∃ a b, F a x ∧ F b y ∧ piece p a b ∧
      let chart := rows p.1 (div.parent p hp.1)
      chart.book.F (a,b) = true ∧
        (¬ Nonempty (Origin p chart) ∨ ∃ o : Origin p chart,
          Z.cell p = o.tile ∧ o.cut a b) := by
  rcases protect_transfer div mf edge with ⟨a,b,ax,by',old|⟨p,hp,e⟩⟩|ring
  · exact (lost (.inl ⟨a,b,ax,by',.inl old⟩)).elim
  · have miss (g : kept p (Z.cell p) a b) : False :=
      lost (.inl ⟨a,b,ax,by',.inr ⟨p,hp,g⟩⟩)
    have ng : ¬ Gap F p := fun gap =>
      lost (.inl (gapSave fit hp gap ⟨a,b,ax,by',e⟩))
    refine ⟨p,hp,(why p hp).resolve_right ng,ng,a,b,ax,by',e,?_⟩
    rcases fit p hp with ⟨gap,_⟩|⟨_,⟨o,eq⟩|⟨no,g⟩⟩
    · exact (ng gap).elim
    · have cut : o.cut a b := by
        by_contra ok
        exact miss (by rw [eq]; exact (o.keep_iff e).mpr ok)
      exact ⟨cut.1,.inr ⟨o,eq,cut⟩⟩
    · exact ⟨Bool.eq_true_of_not_eq_false (fun h => miss ((g a b e).mpr h)),.inl no⟩
  · exact (lost (.inr ring)).elim

/-- The ID of a physical turn is its birth family and original boundary
number. This predicate is entirely on the input side of subdivision.
Only a surviving moving turn traversed by this segment needs a record. -/
def Tracked (rows : Rows m i L M) (F : Lax610153.Walks.System)
    (x y : Tick) (P : Versions m) (number : ℕ) : Prop :=
  moved F (protectedPairs M) x y ∧
  ∀ p : Slice s, ∀ hc : p.1 ∈ M.rings, Moving p → ¬Gap F p →
    ∀ a b, F a x → F b y → piece p a b →
    let chart := rows p.1 hc
    chart.book.F (a,b) = true →
    ∃ o : Origin p chart, chart.book.system.family o.b = P ∧ chart.book.system.label (a,b) = number

theorem cutCharge {rows : Rows m i L M} {div : Division M.rings F D} {Z : Split F D}
    (why : Classified F D) (fit : Fitted rows div Z) (mf : Lax610153.Copies.PartialMatching F)
    {P : Versions m} {label : ℕ} (data : Tracked rows F x y P label)
    (lost : ¬protectedPairs (Z.next M) x y) :
    0 < P.size ∧ P.atIdx (label % P.size) = i := by
  obtain ⟨p,hp,mv,ng,a,b,ax,by',e,hot,alt⟩ := deletion why fit mf data.1 lost
  obtain ⟨z,eq,rfl⟩ := data.2 p (div.parent _ hp.1) mv ng a b ax by' e hot
  obtain ⟨o,_,cut⟩ := alt.resolve_left (fun no => no ⟨z⟩)
  rw [← eq,← o.uniqueBlock z e hot,cut.2]
  exact ⟨Nat.zero_lt_of_lt o.valid,o.who⟩

variable {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
    {k q b : ℕ} {r : Record A (MISR.Integration.m k) (MISR.Integration.s k)}
    {u : Record T (MISR.Integration.m k) (MISR.Integration.s k)}
    {Layers : ℕ → Space n mate}
    {C : Family (MISR.Integration.s k)} {v : Fin (MISR.Integration.m k)}
    {rows : Rows (MISR.Integration.m k) v.val (Layers v.val) C}
    {h : Bounded G H J K r.R u.R}
    {Y : Space (capacity k q b) (priorMate r (change G J r.R u.R))}

theorem Realized.charge (out : Realized h v Layers C rows q b Y)
    {P : Versions (MISR.Integration.m k)} {label : ℕ}
    (data : Tracked rows (change G J r.R u.R) x y P label)
    (lost : ¬Y.offer [(x,y)]) : 0 < P.size ∧ P.atIdx (label % P.size) = v.val := by
  obtain ⟨D,Z,div,why,fit,_,pairs,_⟩ := out.source
  exact cutCharge why fit h.transfer data (fun g => lost ((pairs x y).mpr g))

end MISR.Integration.Destination.Native
