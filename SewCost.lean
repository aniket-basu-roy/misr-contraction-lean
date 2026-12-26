module
public import SewLayer
public import ResCost
@[expose] public section

/-! Bound the tiling charge of the final physical reconstruction once, after
all rounds. The estimate includes both the retained centers and the pad. -/
namespace MISR.Integration.Destination.Native.Render.Sewing
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Predecessor
open Lax610153.Spines Lax610153.Levels
open MISR.Walk MISR.Walk.Overlay
open MISR.Integration.Global (pad)
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {n k : ℕ} {mate : Tick → Option Tick}
    {t : Level S B (m k) (s k)} {X : ℕ → Space n mate}

theorem numeric {a r p d u f W : ℕ} (ha : 1024 ≤ a)
    (hr : r ≤ a*W) (hp : p ≤ W) (hd : d ≤ W) (hu : u ≤ W) (hf : f ≤ p)
    {c : ℕ} (hc : c ≤ a^2) :
    (a+1)^2 * (24*((2*r + p*(2*(c*(2*a)))) + 2*(f*a) + 2*d) + 12*u) + f ≤ a^9*W := by
  let Y (i : ℕ) := a^i*W
  have grow (i : ℕ) : 1024*Y i ≤ Y (i+1) := by
    unfold Y
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ha
  have h01 : 1024*W ≤ Y 1 := by simpa only [Y,Nat.pow_zero,Nat.one_mul] using grow 0
  have h12 := grow 1; simp only [Nat.reduceAdd] at h12
  have h23 := grow 2; simp only [Nat.reduceAdd] at h23
  have h34 := grow 3; simp only [Nat.reduceAdd] at h34
  have row : r ≤ Y 1 := by simpa only [Y,Nat.pow_one] using hr
  have ring : f*a ≤ Y 1 := by
    rw [Nat.mul_comm]
    simpa only [Y,Nat.pow_one] using Nat.mul_le_mul_left a (hf.trans hp)
  have piece : p*(2*(c*(2*a))) ≤ 4*Y 3 := by
    apply (Nat.mul_le_mul hp (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc))).trans
    unfold Y
    rw [show a^3 = a^2*a from Nat.pow_succ a 2,show (4 : ℕ) = 2*2 from rfl]
    exact le_of_eq (by ac_rfl)
  have account : 24*((2*r + p*(2*(c*(2*a)))) + 2*(f*a) + 2*d) + 12*u ≤ Y 4 := by
    omega
  have sq : a+1 ≤ a^2 := by
    have := Nat.mul_le_mul_right a ha
    rw [Nat.pow_two]
    omega
  have main : (a+1)^2 * (24*((2*r + p*(2*(c*(2*a)))) + 2*(f*a) + 2*d) + 12*u) ≤ Y 8 := by
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left sq 2) account).trans
    unfold Y
    rw [← Nat.mul_assoc,← Nat.pow_mul,← Nat.pow_add]
  have h89 := grow 8; simp only [Nat.reduceAdd] at h89
  have extra : W ≤ Y 8 := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  change _ ≤ Y 9
  omega

noncomputable def charge (k : ℕ) (L : Space n mate) :=
  2*rowsAt L + Plan.Round.size L*(2*(s k*(2*2^(m k))))

/-- Incidence and path counts can be estimated on the original indices
before reconstructing, regardless of the padding chosen for the output. -/
theorem price_le (hk : 0 < k) (limit : Reseal.Limit (m k) X)
    (hist : Staggered (Set Cell) ℝ (m k) (oldOffers X))
    (v : Fin (m k)) (M : Family (s k)) (count : M.rings.ncard ≤ Plan.Round.size (X v.val)) :
    allowance t.book M (charge k (X v.val)) ≤
      (2^(m k))^9*(pad t + Plan.Round.total (m k) X) := by
  have low : m k < 2^(m k) := Nat.lt_two_pow_self
  have large : 1024 ≤ m k := by unfold m; omega
  have conv : (List.finRange (m k)).toFinset = Finset.univ := by ext; simp
  have eq : primitiveRows (m k) X = ∑ u : Fin (m k), rowsAt (X u.val) := by
    rw [← conv,List.sum_toFinset _ (List.nodup_finRange _)]
    rfl
  have total : Plan.Round.total (m k) X = ∑ u : Fin (m k), Plan.Round.size (X u.val) := by
    rw [← conv,List.sum_toFinset _ (List.nodup_finRange _)]
    rfl
  refine numeric (by omega) ?_ ?_ ?_ ?_ count (Nat.pow_le_pow_left low.le 2)
  · apply Nat.le_trans _ ((Reseal.cost limit hist).trans
      (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
    rw [eq]
    exact Finset.single_le_sum (f:=fun u : Fin (m k) => rowsAt (X u.val))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  · apply Nat.le_trans _ (Nat.le_add_left _ _)
    rw [total]
    exact Finset.single_le_sum (f:=fun u : Fin (m k) => Plan.Round.size (X u.val))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  · unfold pad; omega
  · have : t.A.U.ncard ≤ previousSize t.A := Nat.le_add_right _ _
    unfold pad; omega

/-- Sum over the common physical reconstruction, including the pad on the
left. In particular no extra additive term is needed in the next level. -/
theorem absorb (hk : 0 < k) (limit : Reseal.Limit (m k) X)
    (hist : Staggered (Set Cell) ℝ (m k) (oldOffers X))
    (a : ∀ v : Fin (m k), Sewing (X v.val) t.book v.val)
    (M : Fin (m k) → Family (s k))
    (count : ∀ v, (M v).rings.ncard ≤ Plan.Round.size (X v.val))
    (bound : ∀ v, (a v).cost ≤ allowance t.book (M v) (charge k (X v.val))) :
    pad t + (∑ v, (a v).cost) ≤ 2^(13*m k)*(pad t + Plan.Round.total (m k) X) := by
  let W := pad t + Plan.Round.total (m k) X
  let q := (2^(m k))^9*W
  have point (v : Fin (m k)) : (a v).cost ≤ q :=
    (bound v).trans (price_le (t:=t) hk limit hist v (M v) (count v))
  have low : m k < 2^(m k) := Nat.lt_two_pow_self
  have extra : pad t ≤ q := (Nat.le_add_right _ _).trans
    (Nat.le_mul_of_pos_left W (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2))))
  calc
    _ ≤ q + ∑ _ : Fin (m k), q := Nat.add_le_add extra (Finset.sum_le_sum (fun v _ => point v))
    _ = (m k+1)*q := by simp [Nat.add_mul,Nat.add_comm]
    _ ≤ 2^(m k)*q := Nat.mul_le_mul_right _ low
    _ = 2^(m k*10)*W := by
      unfold q
      rw [← Nat.mul_assoc,← Nat.pow_succ',Nat.pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right W (Nat.pow_le_pow_right (by decide) (by omega))

end MISR.Integration.Destination.Native.Render.Sewing
