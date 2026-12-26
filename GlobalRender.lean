module
public import GlobalFixed
public import GlobalInitial
public import ResTransfer
@[expose] public section

/-! A concrete source for the next neutral advance. The admitted input
indices must already have authorization on any moving return. -/
namespace MISR.Integration.Global
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Bands
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.Required Lax610153.TimeRanges Lax610153.Walks Lax610153.CyclicStrip
open Lax610153.RowAccounting (totalRows)
open Lax610153.StripFamily (protectedPairs)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Destination Destination.Native Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {V : Finset ι} {k q : ℕ}
    {h : Level S B (m k) (s k)} {T : Fin (m k) → Finset ι}

structure FrameData (h : Level S B (m k) (s k)) where
  N : ℕ
  mate : Tick → Option Tick
  L : ℕ → Space N mate
  M : Fin (m k) → Destination.Family (s k)
  W : Fin (m k) → Paths
  cap : ∀ v, ∀ C ∈ (M v).rings, C.len ≤ 2^(m k)
  hist : Staggered (Set Cell) ℝ (m k) (oldOffers L)
  common : ∀ x y, mate x = some y → h.book.P x y
  loc : ∀ v : Fin (m k), Owns (L v.val) (states h.book)
  rings : ∀ v, Lax610153.StripFamily.Rings h.book (M v).rings
  reverse : ∀ v x y, (M v).path x y → (M v).path y x
  away : ∀ v x y, (M v).path x y → ¬Lax610153.StripFamily.onRing (M v).rings x
  tiling : Lax610153.RowAccounting.rendered h.book M W
  read : ∀ v, Reads L v.val (M v)
  charts : Reseal.Charts M
  installed : ∀ v, Reseal.Installed (charts v) (L v.val)

namespace FrameData
variable (D : FrameData h)

noncomputable def size := pad h + totalRows D.M D.W

def safe (v : Fin (m k)) (e : Tick × Tick) : Prop :=
  (D.M v).path e.1 e.2 ∨ ∃ C, ∃ hc : C ∈ (D.M v).rings, guard C e.1 e.2 ∧
    ((D.charts v C hc).flag e = false ∨ (D.charts v C hc).retain e)

def present (v : Fin (m k)) (i : ι) : Prop :=
  i ∈ h.q.free ∨ ∃ j e, j.bar = S i ∧ ActualEdge h.A h.book.R j e ∧ D.safe v e

theorem present_protected {v : Fin (m k)} {i : ι} (ok : D.present v i) :
    (∃ j ∈ h.q.free, S j = S i) ∨
      ∃ j, represented h.A h.book.R (protectedPairs (D.M v)) j ∧ j.bar = S i := by
  rcases ok with free | ⟨j,e,bar,act,live⟩
  · exact .inl ⟨i,free,rfl⟩
  refine .inr ⟨j,act.represented_iff.mpr ?_,bar⟩
  exact live.imp_right fun ⟨C,hc,g,_⟩ => ⟨C,hc,g⟩

theorem source : Reseal.Input h.book D.M D.W D.L D.size := by
  have inc : ∀ v x y, (D.M v).path x y → h.book.P x y :=
    fun v x y p => D.common _ _ ((D.read v).paths x y p).1.used
  have base := h.book.pairs
  have pair (v : Fin (m k)) : Paired (D.M v).path :=
    ⟨D.reverse v,⟨fun x y z a b => base.matching.1 _ _ _ (inc v x y a) (inc v x z b),
      fun x y z a b => base.matching.2 _ _ _ (inc v y x a) (inc v z x b)⟩,
      fun x p => base.different x (inc v _ _ p)⟩
  refine ⟨D.rings,pair,inc,D.away,D.tiling,D.read,D.cap,D.hist,?_⟩
  unfold size pad Lax610153.RowAccounting.size
  omega

theorem vertex_cost (v : Fin (m k)) :
    previousSize h.A + h.book.D.ncard + layerRows (D.M v) (D.W v) +
      (3 * m k) * h.A.U.ncard ≤ D.size := by
  have old : layerRows (D.M v) (D.W v) ≤ totalRows D.M D.W := by
    unfold totalRows
    exact Finset.single_le_sum (f:=fun i => layerRows (D.M i) (D.W i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  unfold size pad
  omega

end FrameData

def FrameState (V : Finset ι) (h : Level S B (m k) (s k)) (_d q : ℕ)
    (T : Fin (m k) → Finset ι) : Prop :=
  (∀ v, T v ⊆ V) ∧ ∃ D : FrameData h, D.size = q ∧ ∀ v, ∀ i ∈ T v, D.present v i



theorem initial_frame (hk : 0 < k) (d : ℕ) (start : h.q = ⟨V,∅⟩)
    (init : Initial h.A h.book) :
    ∃ q, 1 ≤ q ∧ q ≤ c k ∧ FrameState V h d q (fun _ => V) := by
  obtain ⟨q,one,le,sub,D,size,_⟩ := initial_state hk d start init
  obtain ⟨src,charts,inst⟩ := Reseal.prepare D.source D.charts D.mounted
  let U : FrameData h :=
    ⟨D.N,D.mate,D.L,D.M,D.W,src.cap,D.hist,D.common,D.loc,D.rings,D.reverse,
      D.away,D.tiling,D.read,charts,inst⟩
  refine ⟨q,one,le,sub,U,size,?_⟩
  exact fun _ _ hi => Or.inl (by rw [start]; exact hi)

end MISR.Integration.Global
