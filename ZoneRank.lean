module
public import BirthResult
@[expose] public section

/-! The rank of each point in its coarse return window. -/
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Returns


theorem Moving.rank {s : ℕ} {p : Slice s} (mv : Moving p) (reg : Regular p.1) :
    ∃ r : ℝ → ℕ, (MonotoneOn r p.2 ∨ AntitoneOn r p.2) ∧ (∀ x ∈ p.2, r x < s) ∧
    (∀ x ∈ p.2, p.1.h (p.1.h x) ∈ p.2 → r (p.1.h (p.1.h x)) = r x + 2) := by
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

  let r (x : ℝ) := (C.num x - L).toNat
  refine ⟨r,?_,?_,?_⟩
  · obtain ⟨_,_,I,orb,key⟩ := reg.numbering.intervals t moves
    have mem {x : ℝ} (hx : x ∈ p.2) : x ∈ I (C.num x) :=
      (key _ (spec x hx).1 _).mpr rfl
    obtain ⟨f,_,_,⟨inc,ends⟩|⟨dec,ends⟩⟩ := orb.ends
    · left
      intro x hx y hy le
      have u := mem hx
      have v := mem hy
      rw [ends] at u v
      have row : C.num x ≤ C.num y := by
        by_contra! bad
        have rise := inc.monotone (show C.num y+1 ≤ C.num x by omega)
        exact (v.2.trans_le rise).not_ge (u.1.trans le)
      unfold r
      omega
    · right
      intro x hx y hy le
      have u := mem hx
      have v := mem hy
      rw [ends] at u v
      have row : C.num y ≤ C.num x := by
        by_contra! bad
        have drop := dec.antitone (show C.num x+1 ≤ C.num y by omega)
        exact (u.1.trans_le le).not_ge (v.2.trans drop)
      unfold r
      omega
  · intro x hx
    have bounds := spec x hx
    unfold r
    omega
  · intro x hx _
    have h := spec x hx
    have nz : C.h x ≠ x := h.1 _ ⟨min_le_right _ _,le_max_right _ _⟩
    have nxt : C.h (C.h x) ≠ C.h x := fun e => nz (C.h.injective e)
    change (p.1.num (p.1.h (p.1.h x)) - L).toNat = (C.num x - L).toNat + 2
    rw [reg.numbering.next _ nxt,reg.numbering.next _ nz]
    change (C.num x + 1 + 1 - L).toNat = _
    omega

end MISR.Integration.Destination.Native
