module
public import Mounted
@[expose] public section

/-! Row zero relates the upstream clock to the stored strip. Since both
readings are monotone in some orientation and injective, a point between
the two input times has stored coordinates between their images. -/
namespace MISR.Integration.Destination.Native.Mount
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

private theorem reflectLevel (T : Physical) {x y z : ℝ}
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

theorem coordBetween {s m i n : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {p : Slice s} {a : RowChart m i L p.1} (reg : Regular p.1) {x y z : Tick}
    (hx : x ∈ p.1.base) (hy : y ∈ p.1.base) (hz : z ∈ p.1.base)
    (l : time x ≤ time y) (r : time y ≤ time z) :
    min (a.coord x) (a.coord z) ≤ a.coord y ∧ a.coord y ≤ max (a.coord x) (a.coord z) := by
  obtain ⟨c,clock,read⟩ := (reg.maps 0 reg.positive).read
  have eq (u : Tick) (hu : u ∈ p.1.base) :
      (L.rows a.slot).level 0 (a.coord u) = c (time u) := by
    rw [← read u hu]
    exact congrArg (fun t : Tick => t.1.2) (a.row u hu 0 reg.positive)
  rcases clock.mono with up | down
  · apply reflectLevel (L.rows a.slot) (a.live x hx) (a.live y hy) (a.live z hz)
    · rw [eq _ hx,eq _ hy]
      exact up.monotone l
    · rw [eq _ hy,eq _ hz]
      exact up.monotone r
  · rw [min_comm,max_comm]
    apply reflectLevel (L.rows a.slot) (a.live z hz) (a.live y hy) (a.live x hx)
    · rw [eq _ hz,eq _ hy]
      exact down.antitone r
    · rw [eq _ hy,eq _ hx]
      exact down.antitone l

end MISR.Integration.Destination.Native.Mount
