module
public import Lax610153.SweepCharges
@[expose] public section

/-!
# Reindexing one selected layer for the geometric sweep

The common source, its interval presentation, and the protected pairs in
the selected layer do not depend on the number of *other* layers carried
along in the sweep. Rebuild the record with no history, and keep the
selected layer in position zero. This construction is local to one level.
It does not give a trail on the new index set.
-/

namespace MISR.Integration
open Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation Lax610153.Groups
open Lax610153.Predecessor Lax610153.Bands Lax610153.BandMaps
open Lax610153.CyclicStrip Lax610153.Availability
open Lax610153.StripFamily Lax610153.Strips Lax610153.RowAccounting
open Lax610153.StripSchedule Lax610153.Spines Lax610153.Levels
open Lax610153.SweepCharges Lax610153.Required Lax610153.Extensions
open Lax610153.Versions (Record base)
open scoped Classical

variable {B : Cell} {m s h : ℕ} {ι : Type} {S : ι → Segment} {A : Source B}

noncomputable def layerRows (M : Layer s) (P : Set Strip) :=
  (locations P).ncard + (slots M).ncard

def idleLayer (s : ℕ) : Layer s := ⟨fun _ _ => False, ∅⟩

theorem emptyPaired : Paired (fun _ _ => False) := by
  constructor <;> simp [Lax610153.Copies.PartialMatching]

def shadowRecord (h : ℕ) (r : Record A m s) : Record A h s where
  R := r.R
  P := r.P
  D := r.D
  U := fun _ _ _ => False
  X := fun _ _ _ => False
  range := r.range
  pairs := r.pairs
  table := r.table
  returns := r.returns
  version := fun _ => emptyPaired
  sub := fun _ _ _ a => False.elim a
  real := fun _ _ _ a => False.elim a
  single := fun _ _ _ a => False.elim a
  bound := by
    intro _ _ W ne all
    obtain ⟨v,hv⟩ := ne
    exact False.elim (all v hv)

def shadowLevel (h : ℕ) (t : Level S B m s) (loaded : t.A.M.Nonempty) : Level S B h s :=
  ⟨t.q, t.A, shadowRecord h t.book, t.recorded, Or.inr loaded⟩

def shadowSheet (h : ℕ) (M : Layer s) (P I : Set Strip) : Sheet h s where
  layers := fun j => if j.val = 0 then M else idleLayer s
  paths := fun j => if j.val = 0 then P else I

private theorem idleReady (r : Record A m s) (z : ℕ) : Ready r (idleLayer s) z := by
  refine ⟨?_, emptyPaired, fun _ _ a => False.elim a, fun _ _ a => False.elim a, ?_, ?_⟩
  · constructor <;> simp [idleLayer]
  · refine ⟨∅, ?_, ?_, ?_, ?_⟩ <;> simp [dom, idleLayer]
  · simp [idleLayer]

private theorem reindexReady {r : Record A m s} {z w : ℕ} {M : Layer s}
    (ready : Ready r M z) (le : z ≤ w) : Ready (shadowRecord h r) M w := by
  rcases ready with ⟨⟨fin, reg, inside, sub, apart⟩, pa, inc, away, ⟨F,f,bd,band,eq⟩, num⟩
  exact ⟨⟨fin, reg, inside, sub, apart⟩, pa, inc, away, ⟨F,f,bd.trans le,band,eq⟩, num.trans le⟩

private theorem idleShort {x : Tick} {n : ℕ} (pos : 0 < n)
    (cert : certified (idleLayer s) x n) : False := by
  rcases cert with ⟨a,_,path|⟨C,hC,_⟩⟩
  · exact path 0 pos
  · exact hC

private theorem reindexInvariant (M : Layer s) (P I : Set Strip)
    (hs : 0 < s) (cap : s * 2^m < (base s)^(h-1))
    (short : ∀ x n, certified M x n → n ≤ s * 2^m) :
    invariant (base s) (fun j => certified ((shadowSheet h M P I).layers j)) := by
  intro x n W nonempty all
  by_cases hn : n = 0
  · subst n
    exact Nat.pow_pos (Nat.mul_pos (by decide : 0 < 20) (Nat.pow_pos hs))
  have only : ∀ v ∈ W, (v : Fin h).val = 0 := by
    intro v hv
    by_contra ne
    exact idleShort (s := s) (x := x) (Nat.pos_of_ne_zero hn)
      (by simpa only [shadowSheet, if_neg ne] using all v hv)
  obtain ⟨v,hv⟩ := nonempty
  have one : W = {v} := by
    ext w
    rw [Finset.mem_singleton]
    exact ⟨fun hw => Fin.ext ((only w hw).trans (only v hv).symm), fun e => e.symm ▸ hv⟩
  rw [one, Finset.card_singleton]
  exact (short x n (by simpa only [shadowSheet, if_pos (only v hv)] using all v hv)).trans_lt cap

private theorem idleRows (s : ℕ) (I : Set Strip) :
    layerRows (idleLayer s) I = (locations I).ncard := by
  have e : slots (idleLayer s) = ∅ := by ext; simp [slots, idleLayer]
  simp [layerRows, e]

theorem shadowRows (M : Layer s) (P I : Set Strip) (hh : 0 < h) :
    let X := shadowSheet h M P I
    layerRows M P ≤ totalRows X.layers X.paths ∧
      totalRows X.layers X.paths ≤ layerRows M P + h * (locations I).ncard := by
  let z : Fin h := ⟨0, hh⟩
  let X := shadowSheet h M P I
  let f (v : Fin h) := layerRows (X.layers v) (X.paths v)
  have fz : f z = layerRows M P := by simp [f,X,z,shadowSheet]
  change layerRows M P ≤ ∑ v, f v ∧ ∑ v, f v ≤ layerRows M P + h * (locations I).ncard
  constructor
  · rw [← fz]
    exact Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z)
  · calc
      ∑ v, f v ≤ ∑ v : Fin h, ((if v = z then layerRows M P else 0) + (locations I).ncard) := by
        refine Finset.sum_le_sum ?_
        intro v _
        by_cases e : v = z
        · subst v
          simp [fz]
        · have ne : v.val ≠ 0 := fun ez => e (Fin.ext ez)
          simp [e, f, X, shadowSheet, ne, idleRows]
      _ = layerRows M P + h * (locations I).ncard := by
          simp [Finset.sum_add_distrib]

/-- One selected layer suffices for upstream geometric sweeps. The remaining
indices carry no edges or cycles. The count charges each of them at most
once for every row of the idle tiling. -/
theorem shadow (t : Level S B m s) (loaded : t.A.M.Nonempty)
    (M : Layer s) (P I : Set Strip)
    (hh : 4 ≤ h) (hs : 0 < s) (cap : s * 2^m < (base s)^(h-1))
    (ready : Ready t.book M (2 * layerRows M P))
    (til : Tiling {x ∈ states t.book | ¬onRing M.rings x} M.path P)
    (short : ∀ x n, certified M x n → n ≤ s * 2^m)
    (idle : Tiling (states t.book) (idleLayer s).path I) :
    let u := shadowLevel h t loaded
    let X := shadowSheet h M P I
    presents u.book X ∧
    Q u.book X ≤ previousSize t.A + t.book.D.ncard + layerRows M P + h * (locations I).ncard ∧
    ∀ j, protectedAt u.book X ⟨0,by omega⟩ j ↔ represented t.A t.book.R (protectedPairs M) j := by
  let X := shadowSheet h M P I
  obtain ⟨lo, hi⟩ := shadowRows M P I (show 0 < h by omega)
  refine ⟨⟨⟨?_, reindexInvariant M P I hs cap short⟩, ?_⟩, ?_, ?_⟩
  · intro v
    by_cases ev : v.val = 0
    · have e : X.layers v = M := by simp [X, shadowSheet, ev]
      change Ready (shadowRecord h t.book) (X.layers v) _
      rw [e]
      exact reindexReady ready (Nat.mul_le_mul_left _ lo)
    · have e : X.layers v = idleLayer s := by simp [X, shadowSheet, ev]
      change Ready (shadowRecord h t.book) (X.layers v) _
      rw [e]
      exact idleReady _ _
  · intro v
    change Tiling {x ∈ states t.book | ¬onRing (X.layers v).rings x} (X.layers v).path (X.paths v)
    by_cases ev : v.val = 0
    · simpa only [X, shadowSheet, if_pos ev] using til
    · simpa [X, shadowSheet, ev, idleLayer, onRing] using idle
  · change previousSize t.A + t.book.D.ncard + totalRows X.layers X.paths ≤ _
    rw [Nat.add_assoc (previousSize t.A + t.book.D.ncard)]
    exact Nat.add_le_add_left hi _
  · intro j
    simp [protectedAt, shadowLevel, shadowRecord, shadowSheet]

end MISR.Integration
