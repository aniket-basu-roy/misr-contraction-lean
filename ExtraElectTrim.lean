module
public import PartialResult
public import ResElect
@[expose] public section

/-! Simultaneously trim the pre-regular charts from one round. Fresh
returns are indexed by physical identifier. A return may participate in a
different slot in each version, but only once inside that version. -/
namespace MISR.Integration.Election
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Bands Lax610153.Paths Lax610153.Strips Lax610153.ItineraryWindows
open Lax610153.CyclicStrip Lax610153.Predecessor Lax610153Proofs
open Lax610153.Returns Lax610153.CycleDivision
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Destination Destination.Native Destination.Native.Render RealPL
open scoped Classical

variable {ι J : Type} [Fintype ι] [Fintype J] {k : ℕ}

structure Trims (k : ℕ) (J ι : Type) where
  owner : J → Fin (m k)
  hits : J → Finset ι
  atTime : J → ι → ℝ
  C : J → Cycle (s k)
  width : J → ℕ
  mate : J → Tick → Option Tick
  L : ∀ j, Space (width j) (mate j)
  a : ∀ j, RowChart (m k) (owner j).val (L j) (C j)
  mounts : ∀ j, Mount (a j).book
  rows : ∀ j, LocalRows (C j)
  unique : ∀ i j l, i ∈ hits j → i ∈ hits l → owner j = owner l → j = l

namespace Trims
variable (H : Trims k J ι)

def bad (j : J) (u : Fin (s k)) (i : ι) :=
  (H.C j).h (H.atTime j i) ∉ block (H.C j).h (H.C j).num (s k) u (H.atTime j i)

def lost (u : J → Fin (s k)) (v : Fin (m k)) (i : ι) :=
  ∃ j, H.owner j = v ∧ i ∈ H.hits j ∧ H.bad j (u j) i

def losses (u : J → Fin (s k)) (j : J) (i : ι) := i ∈ H.hits j ∧ H.bad j (u j) i

def stored (j : J) (i : ι) := i ∈ H.hits j

theorem trim_charge (pos : 0 < m k)
    (P : ι → Prop) (inside : ∀ j i, i ∈ H.hits j → P i)
    (u : J → Fin (s k))
    (cheap : ∀ j, s k * ((H.hits j).filter (H.bad j (u j))).card ≤ (H.hits j).card) :
    m k * (∑ v, tally (H.lost u v)) ≤ tally P := by
  have each (i : ι) :
      (Finset.univ.filter (fun v => H.lost u v i)).card ≤
      (Finset.univ.filter (fun j => H.losses u j i)).card := by
    refine Finset.card_le_card_of_surjOn H.owner ?_
    intro v hv
    obtain ⟨j,e,hit,bad⟩ := (Finset.mem_filter.mp hv).2
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit,bad⟩,e⟩
  have misses := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)
  rw [← transpose _ (H.lost u), ← transpose Finset.univ (H.losses u)]
    at misses
  have mass (i : ι) :
      (Finset.univ.filter (fun j => H.stored j i)).card ≤
        m k * (if P i then 1 else 0) := by
    by_cases state : P i
    · rw [if_pos state,Nat.mul_one,← Fintype.card_fin (m k),← Finset.card_univ]
      exact Finset.card_le_card_of_injOn H.owner (fun _ _ => Finset.mem_univ _) (fun j hj l hl =>
        H.unique i j l (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2)
    · have emp : Finset.univ.filter (fun j => H.stored j i) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr (fun j hj => state (inside j i (Finset.mem_filter.mp hj).2))
      simp [emp]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => mass i)
  rw [← transpose Finset.univ H.stored, ← Finset.mul_sum, ← Finset.card_filter] at total
  have balance : s k * (∑ v, tally (H.lost u v)) ≤ m k * tally P := by
    refine (Nat.mul_le_mul_left _ misses).trans (le_trans ?_ total)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have eq : Finset.univ.filter (H.losses u j) =
        (H.hits j).filter (H.bad j (u j)) := by ext i; simp [losses]
    have all : Finset.univ.filter (H.stored j) = H.hits j := by ext i; simp [stored]
    unfold tally
    rw [eq,all]
    exact cheap j
  rw [s,sq,Nat.mul_assoc] at balance
  exact Nat.le_of_mul_le_mul_left balance pos

theorem simultaneous (pos : 0 < m k)
    (P : ι → Prop) (inside : ∀ j i, i ∈ H.hits j → P i) :
    ∃ u : J → Fin (s k), ∃ F : J → Finset (Set ℝ), ∃ T : J → Set ℝ → Fin (s k) → Set ℝ,
      m k * (∑ v, tally (H.lost u v)) ≤ tally P ∧
      (∑ j, ∑ W ∈ F j, {A | (∃ r, T j W r = A) ∧ A.Nonempty}.ncard) ≤ 2*s k*Fintype.card J ∧
      ∀ j, CoreFringe (H.C j).h (H.C j).num (s k) (u j) (time '' (H.C j).base) (F j) ∧
      (∀ live : (middle (u j) (H.C j)).Nonempty, Regular (center (u j) (H.C j)) ∧
        (startCenter (u j) (H.a j) (H.mounts j) (H.rows j) live).Available (H.L j)) ∧
      (∀ W ∈ F j, Border (H.a j) W (T j W)) ∧
      ∀ x y, Uncut (H.C j) (u j) x y →
        ((H.a j).book.F (x,y) = false ∨ Authorized (H.a j).book (x,y)) →
        Edges (H.C j) (u j) (F j) (T j) x y := by
  choose u F T split small live parts count cover using
    fun j => carve (H.a j) (H.mounts j) (H.rows j) (H.hits j) (H.atTime j)
  have bound (j : J) : s k * ((H.hits j).filter (H.bad j (u j))).card ≤ (H.hits j).card := by
    convert small j using 3
    ext i
    simp [bad]
  refine ⟨u,F,T,H.trim_charge pos P inside u bound,?_,fun j => ⟨split j,live j,parts j,cover j⟩⟩
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => count j)
  rwa [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm (Fintype.card J)] at a

end Trims
end MISR.Integration.Election
