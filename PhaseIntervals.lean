module
public import CoordBetween
@[expose] public section
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Opened (Run Grid zone zone_mono)
namespace Mount
variable {m n s i : ℕ} {T : Physical} {D : Book m i T} (H : Mount D) (q : Phase D)

private theorem coreBetween {G : Grid ℝ} {l r w k p z : ℕ} {x y v : ℝ}
    (_hl : l < w) (hr : r < w) (hx : G.Own l x) (hy : G.Own r y)
    (u : zone p k l = z) (t : zone p k r = z) (left : x ≤ v) (right : v ≤ y) :
    ∃ j, j < w ∧ G.Own j v ∧ zone p k j = z := by
  have first : G.z 0 ≤ x := by
    by_cases e : l = 0
    · rw [e] at hx
      exact le_of_not_gt hx.1
    exact ((G.below_later_mark (G.endpoint 0) (show 0 < l by omega)).le.trans
      (le_of_not_gt hx.1))
  obtain ⟨j,hj,g⟩ := gridCover G (first.trans left) (right.trans_lt (G.below_later_mark hy hr))
  exact ⟨j,hj,g,le_antisymm ((zone_mono p k (gridOrder G g hy right)).trans t.le)
    (u.ge.trans (zone_mono p k (gridOrder G hx g left)))⟩

theorem convex {a b t : ℝ} (x : H.Own q a) (y : H.Own q b)
    (lo : min a b ≤ t) (hi : t ≤ max a b) : H.Own q t := by
  obtain ⟨u,l,hl,hx,sx,rfl⟩ := x
  obtain ⟨v,r,hr,hy,sy,rfl⟩ := y
  obtain ⟨w,le,ge,eq⟩ := H.between _ _ _ _ _ hl hr hx hy t lo hi
  rcases le_total u v with h|h
  · rw [min_eq_left h] at le
    rw [max_eq_right h] at ge
    obtain ⟨j,hj,g,c⟩ := coreBetween hl hr hx hy sx sy le ge
    exact ⟨_,j,hj,g,c,eq⟩
  · rw [min_eq_right h] at le
    rw [max_eq_left h] at ge
    obtain ⟨j,hj,g,c⟩ := coreBetween hr hl hy hx sy sx le ge
    exact ⟨_,j,hj,g,c,eq⟩

variable {mate : Tick → Option Tick} {L : Space n mate} {p : Slice s} {a : RowChart m i L p.1}
    (M : Mount a.book)

def region (b : Phase a.book) : Set ℝ := {u ∈ p.2 |
  ∃ x ∈ p.1.base, time x = u ∧ M.Own b (a.coord x)}

theorem baseTime {C : Cycle s} (reg : Regular C) {x y : Tick} (hx : x ∈ C.base)
    (hy : y ∈ C.base) (eq : time x = time y) : x = y :=
  Prod.ext (Prod.ext (reg.band.fixed x hx y hy).1 eq) (reg.band.fixed x hx y hy).2

theorem region_iff (reg : Regular p.1) {x : Tick} (hx : x ∈ p.1.base) (b : Phase a.book) :
    time x ∈ M.region (p:=p) b ↔ time x ∈ p.2 ∧ M.Own b (a.coord x) := by
  constructor
  · rintro ⟨t,y,hy,eq,g⟩
    rw [baseTime reg hy hx eq] at g
    exact ⟨t,g⟩
  · exact fun ⟨t,g⟩ => ⟨t,x,hx,rfl,g⟩

theorem region_unique (reg : Regular p.1) {t : ℝ} {b c : Phase a.book}
    (u : t ∈ M.region (p:=p) b) (v : t ∈ M.region (p:=p) c) : b = c := by
  obtain ⟨_,x,hx,rfl,g⟩ := u
  exact M.unique _ g ((M.region_iff (p:=p) reg hx c).mp v).2

theorem region_convex (reg : Regular p.1) (whole : wholePart p.1 p.2) (b : Phase a.book) :
    (M.region (p:=p) b).OrdConnected := by
  constructor
  rintro _ ⟨hx,x,dx,rfl,u⟩ _ ⟨hz,z,dz,rfl,v⟩ t ht
  have inW := whole.2.1.out hx hz ht
  obtain ⟨y,dy,rfl⟩ := whole.2.2.1 inW
  have bet := coordBetween (p:=p) (a:=a) reg dx dy dz ht.1 ht.2
  exact ⟨inW,y,dy,rfl,M.convex b u v bet.1 bet.2⟩

end Mount
end MISR.Integration.Destination.Native
