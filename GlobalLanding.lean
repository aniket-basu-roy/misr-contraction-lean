module
public import GlobalRender
@[expose] public section

/-! Destination before installation, including room to pay the idle rows
of the shadow sweep and the ordinary common presentation. -/
namespace MISR.Integration.Global
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Bands
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.Required Lax610153.TimeRanges Lax610153.Walks Lax610153.CyclicStrip
open Lax610153.Refinement Lax610153.Subdivision Lax610153.Transfer Lax610153.Update
open Lax610153.Intervals (added)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Destination Destination.Native Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {g : Rules ι}

structure Landing (D : FrameData h) (t : Level S B (m k) (s k)) (e : ℕ) where
  N : Layout B
  G : Lax610153.Children.Family h.A N
  H : Entry → Set ℝ
  J : Entry × Entry → Set ℝ
  K : Entry × Entry → Set ℝ
  step : GeometricStep S t.q e G t.A H J K
  pr : Progress h.q t.q G H J K h.book t.book
  Y : ℕ → Space (capacity k D.size t.A.M.ncard)
    (priorMate h.book (change G J h.book.R t.book.R))
  out : ∀ v, Reseal.Realized pr.bounded v D.L (D.M v) (D.charts v)
    D.size t.A.M.ncard (Y v.val)
  lift : LocalLift (m k) (fromChange pr.bounded).send (oldOffers D.L) (oldOffers Y)
  hist : Staggered (Set Cell) ℝ (m k) (oldOffers Y)
  P : PendingSet (added G H K) Y (m k) (fresh G H K t.book.R)
  count : P.ids.length ≤ (meetings G H).ncard

theorem arrive (hk : 0 < k) (adv : Advance g MateRound.neutralPolicy h e t)
    (loaded : t.A.M.Nonempty) (D : FrameData h) : Nonempty (Landing D t e) := by
  rcases adv.result with ⟨rfl,init⟩ | ⟨N,G,H,J,K,step,pr,_⟩
  · simp [init.marks] at loaded
  obtain ⟨Y,out,_,lift,hist,_,_,P,count,_⟩ :=
    Reseal.advance step pr (Nat.le_refl _) D.source hk D.charts D.installed
  exact ⟨N,G,H,J,K,step,pr,Y,out,lift,hist,P,count⟩

private theorem padded (hk : 0 < k) {n x z y w : ℕ}
    (row : y ≤ 2^(16*m k)*n) (base : x + z ≤ 90000*n) (panels : w ≤ x) :
    x + 3*m k*w + y + z ≤ 2^(30*m k)*n := by
  have hm : 1024 ≤ m k := by unfold m; omega
  have coeff : (1 + 3*m k) * 90000 ≤ 2^(16*m k) := by
    have small : 1 + 3*m k ≤ 4 * 2^(m k) := by
      have a : m k < 2^(m k) := Nat.lt_two_pow_self
      omega
    calc
      _ ≤ (4 * 2^(m k)) * 90000 := Nat.mul_le_mul_right _ small
      _ = (4*90000) * 2^(m k) := by ac_rfl
      _ ≤ 2^19 * 2^(m k) := Nat.mul_le_mul_right _ (by decide)
      _ ≤ _ := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have bigger := (Nat.mul_le_mul_left (1+3*m k) base).trans
    (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right n coeff :
      (1 + 3*m k)*(90000*n) ≤ 2^(16*m k)*n)
  rw [Nat.add_mul,Nat.one_mul] at bigger
  have minor := Nat.mul_le_mul_left (3*m k) (panels.trans (Nat.le_add_right x z))
  have room : 2^(16*m k) + 2^(16*m k) ≤ 2^(30*m k) := by
    rw [← Nat.mul_two,← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cap := Nat.mul_le_mul_right n room
  rw [Nat.add_mul] at cap
  omega

namespace Landing
variable {D : FrameData h} (A : Landing D t e)

theorem broad (hk : 0 < k) :
    pad t + m k * Destination.allowance k D.size t.A.M.ncard + A.P.ids.length ≤
      2^(30 * m k) * (D.size + t.A.M.ncard) := by
  have hq := D.source.price
  unfold Lax610153.RowAccounting.size at hq
  have pt := A.pr.count
  have st := A.step.count
  have c := A.count
  have low : t.A.U.ncard ≤ previousSize t.A := Nat.le_add_right _ _
  refine padded hk ?_ ?_ (low.trans (Nat.le_add_right _ _))
  · exact allowance_sum k D.size t.A.M.ncard
  · omega

theorem allowance (hk : 0 < k) :
    pad t + Plan.Round.total (m k) A.Y + A.P.ids.length ≤
      2^(30 * m k) * (D.size + t.A.M.ncard) := by
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _) (A.broad hk)
  unfold Plan.Round.total
  have b := sumPerVersion (List.finRange (m k)) (fun v => Plan.Round.size (A.Y v.val))
      (Destination.allowance k D.size t.A.M.ncard) (fun v => (A.out v).count)
  rw [List.length_finRange] at b
  exact b

end Landing
end MISR.Integration.Global
