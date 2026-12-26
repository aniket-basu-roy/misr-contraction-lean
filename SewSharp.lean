module
public import SewCost
public import SewStage
public import SewRows
@[expose] public section

/-! Tight reconstruction without charging the panel frame or any ambient
arc. Instead, each live row pays for its own presence in the overlay. -/
namespace MISR.Integration.Destination.Native.Render.Sewing
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (Rings onRing)
open Lax610153.Paths (short)
open Lax610153.Spines Lax610153.Levels
open MISR.Walk MISR.Walk.Overlay
open MISR.Integration.Global (Safe)
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {A : Source B} {n k i : ℕ}
    {mate : Tick → Option Tick} {L : Space n mate} {r : Record A (m k) (s k)}
    {t : Level S B (m k) (s k)} {X : ℕ → Space n mate}

noncomputable def extent (k : ℕ) (L : Space n mate) :=
  (2^(m k)+1)*(24*(charge k L + 2*(Plan.Round.size L * 2^(m k))) + 6*rowsAt L) +
    Plan.Round.size L

/-- Departure charts replace the ambient presentation, which can have
arbitrarily many arcs unrelated to the current version. -/
theorem ofArrival {M : Family (s k)}
    (chart : Reseal.Atlas (m k) i M)
    (available : Reseal.Installed chart L) (cap : ∀ C ∈ M.rings, C.len ≤ 2^(m k))
    (rings : Rings r M.rings) (pair : Paired M.path) (sub : ∀ x y, M.path x y → r.P x y)
    (away : ∀ x y, M.path x y → ¬onRing M.rings x)
    (lift : ∀ w, Switches flip w → (∀ e ∈ w, M.path e.1 e.2) → L.offer w)
    (price : arrivalCost M.path (charge k L)) (small : short M.path (2^(m k)))
    (own : Owns L (states r)) (count : M.rings.ncard ≤ Plan.Round.size L) :
    ∃ a : Sewing L r i, (∀ e, Safe a.chart e ↔ Safe chart e) ∧ a.cost ≤ extent k L := by
  obtain ⟨W,tile,bound⟩ := overlay_tile pair sub price rings cap away small
  refine ⟨⟨M,W,chart,available,cap,rings,tile,pair.reverse,away,lift⟩,
    fun _ => Iff.rfl,Nat.add_le_add (bound.trans (Nat.mul_le_mul_left _ ?_)) count⟩
  have := panels_le_rows own
  have := Nat.mul_le_mul_right (2^(m k)) count
  omega

private theorem extent_le (hk : 0 < k) (limit : Reseal.Limit (m k) X)
    (hist : Staggered (Set Cell) ℝ (m k) (oldOffers X)) (v : Fin (m k)) :
    extent k (X v.val) ≤ (2^(m k))^9*(2^(m k)*Plan.Round.total (m k) X) := by
  have low : m k < 2^(m k) := Nat.lt_two_pow_self
  have large : 1024 ≤ m k := by unfold m; omega
  have conv : (List.finRange (m k)).toFinset = Finset.univ := by ext; simp
  have eq : primitiveRows (m k) X = ∑ u : Fin (m k), rowsAt (X u.val) := by
    rw [← conv,List.sum_toFinset _ (List.nodup_finRange _)]
    rfl
  have total : Plan.Round.total (m k) X = ∑ u : Fin (m k), Plan.Round.size (X u.val) := by
    rw [← conv,List.sum_toFinset _ (List.nodup_finRange _)]
    rfl
  let a := 2^(m k)
  let W := a*Plan.Round.total (m k) X
  have row : rowsAt (X v.val) ≤ W := by
    apply Nat.le_trans _ (Reseal.cost limit hist)
    rw [eq]
    exact Finset.single_le_sum (f:=fun u : Fin (m k) => rowsAt (X u.val))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have lists : Plan.Round.size (X v.val) ≤ W := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left (Plan.Round.total (m k) X)
      (Nat.pow_pos (by decide : 0 < 2)))
    rw [total]
    exact Finset.single_le_sum (f:=fun u : Fin (m k) => Plan.Round.size (X u.val))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have exp := numeric (a:=a) (c:=s k) (d:=0) (by unfold a; omega)
    (row.trans (Nat.le_mul_of_pos_left W (Nat.pow_pos (by decide : 0 < 2))))
    lists (Nat.zero_le _) row le_rfl (Nat.pow_le_pow_left low.le 2)
  refine Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul
    (Nat.le_self_pow (by decide : 2 ≠ 0) _) ?_) _) exp
  unfold charge a
  omega

/-- No additive panel term and no dependence on the number of rounds. -/
theorem tight (hk : 0 < k) (limit : Reseal.Limit (m k) X)
    (hist : Staggered (Set Cell) ℝ (m k) (oldOffers X))
    (a : ∀ v : Fin (m k), Sewing (X v.val) t.book v.val)
    (bound : ∀ v, (a v).cost ≤ extent k (X v.val)) :
    (∑ v, (a v).cost) ≤ 2^(13*m k)*Plan.Round.total (m k) X := by
  let W := Plan.Round.total (m k) X
  let q := (2^(m k))^9*(2^(m k)*W)
  have point (v : Fin (m k)) : (a v).cost ≤ q :=
    (bound v).trans (extent_le hk limit hist v)
  have low : m k < 2^(m k) := Nat.lt_two_pow_self
  calc
    _ ≤ ∑ _ : Fin (m k), q := Finset.sum_le_sum (fun v _ => point v)
    _ = m k*q := by simp
    _ ≤ 2^(m k)*q := Nat.mul_le_mul_right _ low.le
    _ = 2^(m k*11)*W := by
      unfold q
      rw [← Nat.mul_assoc,← Nat.pow_succ',← Nat.mul_assoc,← Nat.pow_succ,Nat.pow_mul]
    _ ≤ _ := Nat.mul_le_mul_right W (Nat.pow_le_pow_right (by decide) (by omega))

end MISR.Integration.Destination.Native.Render.Sewing
