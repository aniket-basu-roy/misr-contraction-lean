module
public import ReadLayer
public import ShadowSize
public import Shadow
public import Ready
public import ImprovedRetention
public import OverlayCount
@[expose] public section

/-! Inputs for the remaining construction. These are snapshots, including the
relation between the new row charts and the strips read by the older sweeps.
No sweep, credit bound, region tree or dissection is assumed. -/
namespace MISR.Integration
open Lax610153.Groups Lax610153.Bands Lax610153.Spines Lax610153.Predecessor
open Lax610153.StripFamily Lax610153.Strips Lax610153.Levels Lax610153.SweepCharges
open Lax610153.Required Lax610153.Extensions
open MISR.Cost
variable {ι : Type} {B : Cell} {S : ι → Segment}
    {T V : Finset ι} {k : ℕ} {v : Fin (m k)}

structure Drawing (B : Cell) (S : ι → Segment) (T : Finset ι)
    (k : ℕ) (v : Fin (m k)) (q b r e : ℕ) where
  level : Level S B (m k) (s k)
  loaded : level.A.M.Nonempty
  spines : b = level.A.M.ncard
  price : limits S level.q.free level.A e
  build : Rebuild (Set Cell) ℝ k q b r
  selected : Layer (s k)
  paths : Set Strip
  reading : Reads build.layers v.val selected
  common : ∀ x y, build.mate x = some y → level.book.P x y
  rings : Rings level.book selected.rings
  reverse : ∀ x y, selected.path x y → selected.path y x
  away : ∀ x y, selected.path x y → ¬onRing selected.rings x
  tiling : Tiling {x ∈ states level.book | ¬onRing selected.rings x} selected.path paths
  size : previousSize level.A + level.book.D.ncard + layerRows selected paths +
    (3*m k)*level.A.U.ncard ≤ r
  present : ∀ i ∈ T, (∃ j ∈ level.q.free, S j = S i) ∨
    ∃ j, represented level.A level.book.R (protectedPairs selected) j ∧ j.bar = S i

/-- Determinism, loop exclusion, and the two storage counts are derived. -/
theorem Drawing.ready {q b r e : ℕ} (p : Drawing B S T k v q b r e) :
    Ready p.level.book p.selected (2 * layerRows p.selected p.paths) := by
  have sub : ∀ x y, p.selected.path x y → p.level.book.P x y :=
    fun x y step => p.common x y (p.reading.paths x y step).1.used
  have base := p.level.book.pairs
  exact readyOfTiling (M := p.selected) p.rings ⟨p.reverse,
    ⟨fun x y z a b => base.matching.1 _ _ _ (sub x y a) (sub x z b),
     fun x y z a b => base.matching.2 _ _ _ (sub y x a) (sub z x b)⟩,
    fun x f => base.different x (sub _ _ f)⟩ sub p.away p.tiling

/-- One selected version survives through a decreasing list of thresholds.
The last index records the weighted spine charge. -/
inductive Descent (B : Cell) (S : ι → Segment) (T : Finset ι)
    (k : ℕ) (v : Fin (m k)) : ℕ → ℕ → ℕ → Prop
  | done {q : ℕ} : Descent B S T k v (gap k) q 0
  | step {e q r b z : ℕ} (level : Drawing B S T k v q b r e)
      (tail : Descent B S T k v e r z) :
      Descent B S T k v (gap k * e) q (e*b + z)

theorem Descent.floor {d q z : ℕ} (h : Descent B S T k v d q z) (hk : 0 < k) :
    gap k ≤ d := by
  induction h with
  | done => exact Nat.le_refl _
  | step _ _ ih =>
    have low := (gap_lower hk).2
    exact Nat.le_mul_of_pos_right _ (by omega)

/-- Actual version loss is accounted for in aggregate before a single
index is chosen. The root can use a frame sweep with capacity K*d. -/
structure Schedule (B : Cell) (S : ι → Segment) (V : Finset ι) (k : ℕ) where
  T : ℕ → Finset ι
  sub : ∀ v : Fin (m k), T v.val ⊆ V
  length : ℕ
  R : ℕ → RoundStats (m k) (rounds (m k))
  assigned : ℕ → ℕ
  once : sumLt assigned length ≤ V.card
  start : ∀ i, i < length → (R i).pending 0 ≤ assigned i
  charged : sumLt (fun v => V.card - (T v).card) (m k) ≤
    sumLt (fun i => sumLt (R i).charged (rounds (m k)) +
      m k * (R i).pending (rounds (m k))) length + V.card
  levels : ∀ v : Fin (m k), ∃ d q z : ℕ, 1 ≤ q ∧ q ≤ c k ∧ z ≤ 2*V.card ∧
    (T v.val).card ≤ K k*d ∧ Descent B S (T v.val) k v d q z

def GeometricConstruction : Prop :=
  ∀ k, 2 < k → ∀ (ι : Type) (B : Cell), Lax610153.Definitions.proper B →
    ∀ (S : ι → Segment) (V : Finset ι), Free S V B → Nonempty (Schedule B S V k)

theorem Schedule.choose (h : Schedule B S V k) (hk : 0 < k) :
    ∃ v : Fin (m k), (1-1/(128*(k:ℚ)))*(V.card:ℚ) ≤ ((h.T v.val).card:ℚ) := by
  obtain ⟨v,hv⟩ := retained_finite (h:=h.length) (n:=V.card) hk h.R h.assigned
    (fun i => (h.T i).card) h.once h.start h.charged
  refine ⟨v,?_⟩
  have bound : (128:ℚ)*k * (V.card - ((h.T v.val).card:ℚ)) ≤ V.card := by
    rw [← Nat.cast_sub (Finset.card_le_card (h.sub v))]
    exact_mod_cast hv
  have pos : (0:ℚ) < k := by exact_mod_cast hk
  have small := (le_div_iff₀' (show (0:ℚ) < 128*k by positivity)).mpr bound
  rw [sub_mul,one_mul,div_mul_eq_mul_div,one_mul]
  exact sub_le_comm.mp small

end MISR.Integration
