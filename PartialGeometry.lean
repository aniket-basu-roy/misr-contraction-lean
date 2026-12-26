module
public import PhaseSplit
public import RenderNative
@[expose] public section

/-! Geometry prior to storage. Adapted from the native subdivision proof
to remove whole-block closure at both the strip and window levels. -/
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Bands Lax610153.CyclicStrip
open Lax610153.ItineraryWindows Lax610153.Paths Lax610153.Orientation Lax610153.Returns
open Lax610153.CycleDivision

structure LocalRows {s : ℕ} (C : Cycle s) : Prop where
  band : Band C.base
  positive : 0 < C.len
  maps : ∀ i < C.len, LocalMap C.base (C.row i)
  unique : ∀ i < C.len, ∀ j < C.len, ∀ x ∈ C.base, ∀ y ∈ C.base,
    (C.row i x).1 = (C.row j y).1 → i = j ∧ x = y
  numbering : Numbering C.h C.num

def Truncated {s : ℕ} (p : Slice s) :=
  p.2.OrdConnected ∧ ∃ t, ∃ u : Fin s, p.1.h t ≠ t ∧ p.2 ⊆ block p.1.h p.1.num s u t

end MISR.Integration.Destination.Native
namespace MISR.Integration.Destination.Native.Mount
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

private theorem reflectLevelClip (T : Physical) {x y z : ℝ}
    (hx : T.dom x) (hy : T.dom y) (hz : T.dom z)
    (l : T.level 0 x ≤ T.level 0 y) (r : T.level 0 y ≤ T.level 0 z) :
    min x z ≤ y ∧ y ≤ max x z := by
  rcases T.oriented 0 (Nat.zero_le _) with up | down
  · have inc {a b : ℝ} (ha : T.dom a) (hb : T.dom b)
        (h : T.level 0 a ≤ T.level 0 b) : a ≤ b := by
      rcases le_total a b with d|d
      · exact d
      exact (T.inject 0 (Nat.zero_le _) a b ha hb (le_antisymm h (up hb ha d))).le
    exact ⟨(min_le_left _ _).trans (inc hx hy l),(inc hy hz r).trans (le_max_right _ _)⟩
  · have dec {a b : ℝ} (ha : T.dom a) (hb : T.dom b)
        (h : T.level 0 a ≤ T.level 0 b) : b ≤ a := by
      rcases le_total b a with d|d
      · exact d
      exact (T.inject 0 (Nat.zero_le _) a b ha hb (le_antisymm h (down ha hb d))).symm.le
    exact ⟨(min_le_right _ _).trans (dec hy hz r),(dec hx hy l).trans (le_max_left _ _)⟩

theorem coordBetweenClip {s m i n : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {p : Slice s} {a : RowChart m i L p.1} (reg : LocalRows p.1) {x y z : Tick}
    (hx : x ∈ p.1.base) (hy : y ∈ p.1.base) (hz : z ∈ p.1.base)
    (l : time x ≤ time y) (r : time y ≤ time z) :
    min (a.coord x) (a.coord z) ≤ a.coord y ∧ a.coord y ≤ max (a.coord x) (a.coord z) := by
  obtain ⟨c,clock,read⟩ := (reg.maps 0 reg.positive).read
  have eq (u : Tick) (hu : u ∈ p.1.base) :
      (L.rows a.slot).level 0 (a.coord u) = c (time u) := by
    rw [← read u hu]
    exact congrArg (fun t : Tick => t.1.2) (a.row u hu 0 reg.positive)
  rcases clock.mono with up | down
  · apply reflectLevelClip (L.rows a.slot) (a.live x hx) (a.live y hy) (a.live z hz)
    · rw [eq _ hx,eq _ hy]
      exact up.monotone l
    · rw [eq _ hy,eq _ hz]
      exact up.monotone r
  · rw [min_comm,max_comm]
    apply reflectLevelClip (L.rows a.slot) (a.live z hz) (a.live y hy) (a.live x hx)
    · rw [eq _ hz,eq _ hy]
      exact down.antitone r
    · rw [eq _ hy,eq _ hx]
      exact down.antitone l

end MISR.Integration.Destination.Native.Mount
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Opened (Run Grid zone zone_mono)
namespace Mount
variable {m n s i : ℕ} {T : Physical} {D : Book m i T} (H : Mount D) (q : Phase D)
variable {mate : Tick → Option Tick} {L : Space n mate} {p : Slice s} {a : RowChart m i L p.1}
    (M : Mount a.book)

theorem baseTimeClip {C : Cycle s} (reg : LocalRows C) {x y : Tick} (hx : x ∈ C.base)
    (hy : y ∈ C.base) (eq : time x = time y) : x = y :=
  Prod.ext (Prod.ext (reg.band.fixed x hx y hy).1 eq) (reg.band.fixed x hx y hy).2

theorem region_iffClip (reg : LocalRows p.1) {x : Tick} (hx : x ∈ p.1.base) (b : Phase a.book) :
    time x ∈ M.region (p:=p) b ↔ time x ∈ p.2 ∧ M.Own b (a.coord x) := by
  constructor
  · rintro ⟨t,y,hy,eq,g⟩
    rw [baseTimeClip reg hy hx eq] at g
    exact ⟨t,g⟩
  · exact fun ⟨t,g⟩ => ⟨t,x,hx,rfl,g⟩

theorem region_uniqueClip (reg : LocalRows p.1) {t : ℝ} {b c : Phase a.book}
    (u : t ∈ M.region (p:=p) b) (v : t ∈ M.region (p:=p) c) : b = c := by
  obtain ⟨_,x,hx,rfl,g⟩ := u
  exact M.unique _ g ((M.region_iffClip (p:=p) reg hx c).mp v).2

theorem region_convexClip (reg : LocalRows p.1) (whole : p.2.OrdConnected ∧ p.2 ⊆ time '' p.1.base) (b : Phase a.book) :
    (M.region (p:=p) b).OrdConnected := by
  constructor
  rintro _ ⟨hx,x,dx,rfl,u⟩ _ ⟨hz,z,dz,rfl,v⟩ t ht
  have inW := whole.1.out hx hz ht
  obtain ⟨y,dy,rfl⟩ := whole.2 inW
  have bet := coordBetweenClip (p:=p) (a:=a) reg dx dy dz ht.1 ht.2
  exact ⟨inW,y,dy,rfl,M.convex b u v bet.1 bet.2⟩

theorem regionArcClip (reg : LocalRows p.1) (b : Phase a.book) {V : Set ℝ}
    (sub : V ⊆ M.region (p:=p) b) {x y : Tick} (e : arc p.1 (part p.1 V) x y) :
    Authorized a.book (x,y) := by
  obtain ⟨v,hv,l,hl,w,hw,r,hr,st,rfl,rfl⟩ := e
  have u := ((M.region_iffClip (p:=p) reg hv.1 b).mp (sub hv.2)).2
  have v' := ((M.region_iffClip (p:=p) reg hw.1 b).mp (sub hw.2)).2
  have len := a.len
  rcases st with ⟨lt,eq,rfl⟩|⟨last,eq,rfl⟩
  · subst w
    have g := M.rowAuth b u (j:=l) (by omega)
    rw [a.row v hv.1 l hl,a.row v hv.1 _ hr,show flip (other (p.1.row l v)) = _ from
      twice (p.1.row l v)] at g
    exact g
  · have el : l = (L.rows a.slot).d := by omega
    subst l
    rw [← rightTip (p:=p) (a:=a) hv.1,← leftTip (p:=p) (a:=a) hw.1]
    apply M.turnAuth b u v'
    rw [rightTip (p:=p) (a:=a) hv.1,leftTip (p:=p) (a:=a) hw.1]
    exact a.turn v hv.1 w hw.1 eq

theorem regionLiftClip (reg : LocalRows p.1) (b : Phase a.book) {V : Set ℝ}
    (sub : V ⊆ M.region (p:=p) b) {w : Word Tick} (sw : Switches flip w)
    (each : ∀ e ∈ w, edges p.1 (part p.1 V) e.1 e.2) : L.offer w := by
  by_cases empty : w = []
  · exact .inl empty
  refine a.book.native_offer a.stored ⟨sw,fun f hf =>
    a.book.forget (a.arcOfEdge (W:=V) (each f hf)),.inr ?_⟩
  apply glueRuns a.book.opposite M.deterministic empty sw
  intro e he
  rcases each e he with f|f
  · exact M.regionArcClip reg b sub f
  · exact reverseAuth (M.regionArcClip reg b sub f)

end Mount
end MISR.Integration.Destination.Native
