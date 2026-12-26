module
public import BirthResult
@[expose] public section

/-! Disjoint two-step witnesses give a strict bound even when the
coarse and native endpoints do not coincide. -/
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Returns

private theorem two_step_count {n s : ℕ} (a : ℕ → ℤ) (L : ℤ)
    (pos : 0 < s) (bounds : ∀ i, i < n → L ≤ a i ∧ a i + 2 < L + s)
    (step : ∀ i, i+1 < n → a i + 2 ≤ a (i+1)) : 2*n < s := by
  by_cases nz : n = 0
  · omega
  have lower : ∀ i, i < n → L + 2*(i : ℤ) ≤ a i := by
    intro i
    induction i with
    | zero =>
      intro h
      simpa using (bounds 0 h).1
    | succ i ih =>
      intro h
      have prev := ih (by omega)
      have next := step i h
      omega
  have lo := lower (n-1) (by omega)
  have hi := (bounds (n-1) (by omega)).2
  omega

theorem Moving.triples {s n : ℕ} {p : Slice s} (mv : Moving p) (reg : Regular p.1)
    (z : ℕ → ℝ) (live : ∀ j, j < n → z j ∈ p.2 ∧ p.1.h (p.1.h (z j)) ∈ p.2)
    (sep : ∀ i j, i < n → j < n → i < j →
      max (z i) (p.1.h (p.1.h (z i))) < min (z j) (p.1.h (p.1.h (z j)))) :
    2*n < s := by
  obtain ⟨t,_,moves,eq⟩ := mv
  let C := p.1
  have hs : 0 < s := Nat.zero_lt_of_lt C.shift.isLt
  let q := (C.num t - C.shift.val) / (s : ℤ)
  let L := q * (s : ℤ) + C.shift.val
  have spec (x : ℝ) (hx : x ∈ p.2) :
      x ∈ component C.h t ∧ L ≤ C.num x ∧ C.num x < L + s := by
    rw [eq,block,if_neg moves] at hx
    have span : (C.num x - C.shift.val) / (s : ℤ) = q := hx.2
    rw [Int.ediv_eq_iff_of_pos (Int.natCast_pos.mpr hs)] at span
    exact ⟨hx.1,by unfold L; omega,by unfold L; omega⟩
  let last := fun i => C.h (C.h (z i))
  have two (i : ℕ) (hi : i < n) : C.num (last i) = C.num (z i) + 2 := by
    have nz : C.h (z i) ≠ z i := (spec _ (live i hi).1).1 _
      ⟨min_le_right _ _, le_max_right _ _⟩
    have nxt : C.h (C.h (z i)) ≠ C.h (z i) := fun h => nz (C.h.injective h)
    change p.1.num (p.1.h (p.1.h (z i))) = p.1.num (z i) + 2
    rw [reg.numbering.next _ nxt,reg.numbering.next _ nz]
    omega
  have box (i : ℕ) (hi : i < n) :
      L ≤ C.num (z i) ∧ C.num (z i)+2 < L+s := by
    refine ⟨(spec _ (live i hi).1).2.1,?_⟩
    rw [← two i hi]
    exact (spec _ (live i hi).2).2.2
  obtain ⟨_,_,I,orb,key⟩ := reg.numbering.intervals t moves
  have mem {x : ℝ} (hx : x ∈ p.2) : x ∈ I (C.num x) :=
    (key _ (spec x hx).1 _).mpr rfl
  obtain ⟨f,_,_,⟨inc,ends⟩|⟨dec,ends⟩⟩ := orb.ends
  · apply two_step_count (fun i => C.num (z i)) L hs box
    intro i hi
    have lt : i < n := by omega
    have before : last i < z (i+1) :=
      (le_max_right _ _).trans_lt ((sep i (i+1) lt hi (by omega)).trans_le (min_le_left _ _))
    have u : last i ∈ I (C.num (last i)) := mem (live i lt).2
    have v : z (i+1) ∈ I (C.num (z (i+1))) := mem (live (i+1) hi).1
    rw [ends] at u v
    rw [← two i lt]
    by_contra! bad
    have rise := inc.monotone (show C.num (z (i+1))+1 ≤ C.num (last i) by omega)
    exact (v.2.trans_le rise).not_ge (u.1.trans before.le)
  · apply two_step_count (fun i => -C.num (z i)) (3-L-s) hs
    · intro i hi
      have b := box i hi
      omega
    intro i hi
    have lt : i < n := by omega
    have before : z i < last (i+1) :=
      (le_max_left _ _).trans_lt ((sep i (i+1) lt hi (by omega)).trans_le (min_le_right _ _))
    have u : z i ∈ I (C.num (z i)) := mem (live i lt).1
    have v : last (i+1) ∈ I (C.num (last (i+1))) := mem (live (i+1) hi).2
    rw [ends] at u v
    have row : C.num (last (i+1)) ≤ C.num (z i) := by
      by_contra! bad
      have drop := dec.antitone (show C.num (z i)+1 ≤ C.num (last (i+1)) by omega)
      exact (u.1.trans before).not_ge (v.2.trans drop)
    have e := two (i+1) hi
    omega
end MISR.Integration.Destination.Native
