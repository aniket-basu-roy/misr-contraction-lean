module
public import OpenedSeparation
@[expose] public section

/-! Repeated returns are tested using the old physical labels. The transfer
map is always the partial injection supplied by the bounded panel refinement. -/
namespace MISR.Integration.Destination
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (Ready protectedPairs)
open Lax610153.CycleDivision
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {B : Cell} {A : Source B} {N : Lax610153.Subdivision.Layout B}
    {G : Lax610153.Children.Family A N}
    {H : Lax610153.Transfer.Entry → Set ℝ}
    {J K : Lax610153.Transfer.Entry × Lax610153.Transfer.Entry → Set ℝ}
    {R V : Ranges} {n m s : ℕ} {mate : Tick → Option Tick}
    {L : ℕ → Space n mate} {M : Fin m → Family s} {D : Fin m → Set (Slice s)}

theorem RowChart.atBoundary {i : ℕ} {C : Cycle s} (a : RowChart m i (L i) C)
    (T : Transfer (Set Cell) ℝ) (Q : Opened.Run a.book.system) (two : Q.n = 2)
    {j : ℕ} (land : Q.point 1 = (a.book.system.grid Q.b).z j)
    (k : ℕ) (hk : k < (a.book.system.family Q.b).size)
    (rank : (a.book.system.family Q.b).atIdx k = i)
    {w : Word Tick} (sw : Switches flip w) (c : Carries T.send Q.path w) :
    a.permitted T w ↔ k ≠ a.book.system.omitted Q.b ∧
       j % (a.book.system.family Q.b).size ≠ k ∧
       (j+1) % (a.book.system.family Q.b).size ≠ k := by
  rw [← Q.boundary_offers two land k hk,rank]
  constructor
  · rintro (short|⟨P,hp,scan⟩)
    · rw [← c.hits_eq (T.paint _),Q.count_path,two] at short
      omega
    · obtain ⟨v,sub,d⟩ := ((scanned_iff T _ _).mp scan).factor
      exact ⟨P,(a.residue_iff P).mp hp,by rw [c.unique T.inj d]; exact sub⟩
  · rintro ⟨P,hp,sub⟩
    exact .inr ⟨P,(a.residue_iff P).mpr hp,
      (scanned_iff T _ _).mpr (along_of_factor sw sub c)⟩

/-- Identifying each upstream cycle with a native row list is additional
source geometry beyond the length-only condition in Reads.cycles. -/
abbrev NativeRows (L : ℕ → Space n mate) (M : Fin m → Family s) :=
  ∀ v : Fin m, ∀ C ∈ (M v).rings, RowChart m v.val (L v.val) C

variable (h : Bounded G H J K R V) (rows : NativeRows L M)
    (div : ∀ v, Division (M v).rings (change G J R V) (D v))
    (why : ∀ v, Classified (change G J R V) (D v))

def openedOffers (h : Bounded G H J K R V) (rows : NativeRows L M)
    (div : ∀ v, Division (M v).rings (change G J R V) (D v)) : Offers Tick :=
  fun i w => ∃ v : Fin m, v.val = i ∧
    ∃ p, ∃ hp : p ∈ openedSet (change G J R V) (D v),
      RowChart.sliceWalk (change G J R V) p w ∧
      (rows v p.1 ((div v).parent _ hp.1)).permitted (fromChange h) w

/-- The predicate uses destination switches, images of individual links,
and the original staggered scan. It contains no source-availability premise. -/
theorem openedLocalLift :
    LocalLift m (fromChange h).send (oldOffers L) (openedOffers h rows div) := by
  rintro _ _ w _ ⟨v,rfl,p,hp,hw,test⟩
  let a := rows v p.1 ((div v).parent _ hp.1)
  exact a.permittedLift _ test (a.walk h (W:=p.2) hw)

theorem openedHistory (prev : Staggered (Set Cell) ℝ m (oldOffers L)) :
    Staggered (Set Cell) ℝ m (openedOffers h rows div) :=
  .transfer prev (fromChange h).inj (openedLocalLift h rows div)

theorem openedShared {w : Word Tick} (pos : 0 < w.length)
    (live : ∃ i, i < m ∧ openedOffers h rows div i w) :
    ∃ u, Carries (fromChange h).send u w ∧ u.length = w.length ∧
      (∀ v, Carries (fromChange h).send v w → v = u) ∧
      ∀ j, j < m → openedOffers h rows div j w → (L j).offer u :=
  simultaneous_lift_all (fromChange h).inj (openedLocalLift h rows div) pos live

theorem openedSingle (v : Fin m) (x y : Tick) :
    openedOffers h rows div v.val [(x,y)] ↔
      ∃ p ∈ openedSet (change G J R V) (D v), moved (change G J R V) (piece p) x y := by
  constructor
  · rintro ⟨i,iv,p,hp,hw,_⟩
    have eq : i = v := Fin.ext iv
    subst i
    exact ⟨p,hp,hw.2 _ (List.mem_singleton_self _)⟩
  · rintro ⟨p,hp,e⟩
    exact ⟨v,rfl,p,hp,⟨True.intro,by simpa only [List.mem_singleton,forall_eq] using e⟩,
      (rows v p.1 ((div v).parent _ hp.1)).permitted_one _ _⟩

include why in
/-- A single new pair discharges the test throughout its slice. -/
theorem exposedOffers (v : Fin m) {p : Slice s} (hp : p ∈ openedSet (change G J R V) (D v))
    {x y : Tick} (image : moved (change G J R V) (piece p) x y)
    (new : ¬moved (change G J R V) (protectedPairs (M v)) x y)
    {w : Word Tick} (hw : RowChart.sliceWalk (change G J R V) p w) :
    openedOffers h rows div v.val w :=
  ⟨v,rfl,p,hp,hw,.inl (exposedLift h (rows v p.1 ((div v).parent _ hp.1))
    (div v) (why v) hp image new hw).1⟩

def ClockAlignment (rows : NativeRows L M) : Prop :=
  ∀ v C hc, (rows v C hc).Aligned

include why in
theorem rawOpened_iff (align : ClockAlignment rows) (v : Fin m) (w : Word Tick) :
    openedOffers h rows div v.val w ↔
      ∃ p ∈ openedSet (change G J R V) (D v), RowChart.sliceWalk (change G J R V) p w := by
  constructor
  · rintro ⟨i,iv,p,hp,hw,_⟩
    have eq : i = v := Fin.ext iv
    subst i
    exact ⟨p,hp,hw⟩
  · rintro ⟨p,hp,hw⟩
    exact ⟨v,rfl,p,hp,hw,(rows v p.1 ((div v).parent _ hp.1)).allPermitted h
      (align v _ _) (why v) (W:=p.2) hp hw⟩

end MISR.Integration.Destination
