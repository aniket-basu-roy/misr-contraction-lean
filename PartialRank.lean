module
public import PartialGeometry
@[expose] public section
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Returns


theorem Truncated.rank {s : ℕ} {p : Slice s} (mv : Truncated p) (reg : LocalRows p.1) :
    ∃ r : ℝ → ℕ, (MonotoneOn r p.2 ∨ AntitoneOn r p.2) ∧ (∀ x ∈ p.2, r x < s) ∧
    (∀ x ∈ p.2, p.1.h (p.1.h x) ∈ p.2 → r (p.1.h (p.1.h x)) = r x + 2) := by
  obtain ⟨_,t,r0,moves,sub⟩ := mv
  let C := p.1
  have hs : 0 < s := Nat.zero_lt_of_lt C.shift.isLt
  let q := (C.num t - r0.val) / (s : ℤ)
  let L := q * (s : ℤ) + r0.val
  have spec (x : ℝ) (hx : x ∈ p.2) :
      x ∈ component C.h t ∧ L ≤ C.num x ∧ C.num x < L + s := by
    replace hx := sub hx
    rw [block,if_neg moves] at hx
    have span : (C.num x - r0.val) / (s : ℤ) = q := hx.2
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

open Compress

theorem firstTilesClip {s : ℕ} {p : Slice s} (mv : Truncated p) (reg : LocalRows p.1) (Z : Set (Set ℝ))
    (sub : ∀ z ∈ Z, z ⊆ p.2) (conv : ∀ z ∈ Z, z.OrdConnected)
    (apart : ∀ z ∈ Z, ∀ u ∈ Z, ∀ x ∈ z, x ∈ u → z = u) :
    ∃ P : ℝ → ℕ, (MonotoneOn P p.2 ∨ AntitoneOn P p.2) ∧
      (∀ x ∈ p.2, P x < s) ∧ (∀ z ∈ Z, ∀ x ∈ z, ∀ y ∈ z, P x = P y) ∧
      ∀ j, let V := {x ∈ p.2 | P x = j}
           (∃ z ∈ Z, V ⊆ z) ∨ ¬∃ x ∈ V, p.1.h (p.1.h x) ∈ V := by
  obtain ⟨r,mono,cap,stepClip⟩ := mv.rank reg
  choose label bound using chooseLabel r
  let P := fun x => label (blockAt Z x)
  have bnd (x : ℝ) : Bounds r (blockAt Z x) (P x) := bound _ ⟨x,inside Z x⟩
  have inc (h : MonotoneOn r p.2) {x y : ℝ} (hx : x ∈ p.2) (hy : y ∈ p.2)
      (le : x ≤ y) (ne : blockAt Z x ≠ blockAt Z y) :
      Before r (blockAt Z x) (blockAt Z y) := fun _ hu _ hv =>
    h (Compress.subset sub hx hu) (Compress.subset sub hy hv) (Compress.order apart conv le ne hu hv)
  have dec (h : AntitoneOn r p.2) {x y : ℝ} (hx : x ∈ p.2) (hy : y ∈ p.2)
      (le : x ≤ y) (ne : blockAt Z x ≠ blockAt Z y) :
      Before r (blockAt Z y) (blockAt Z x) := fun _ hv _ hu =>
    h (Compress.subset sub hx hu) (Compress.subset sub hy hv) (Compress.order apart conv le ne hu hv)
  refine ⟨P,?_,?_,?_,?_⟩
  · rcases mono with h|h
    · left
      intro x hx y hy le
      by_cases same : blockAt Z x = blockAt Z y
      · exact (congrArg label same).le
      · exact label_le (bnd x) (bnd y) (inc h hx hy le same)
    · right
      intro x hx y hy le
      by_cases same : blockAt Z x = blockAt Z y
      · exact (congrArg label same).ge
      · exact label_le (bnd y) (bnd x) (dec h hx hy le same)
  · intro x hx
    obtain ⟨u,hu,le⟩ := (bnd x).2.1
    exact le.trans_lt (cap u (Compress.subset sub hx hu))
  · intro z hz x hx y hy
    exact congrArg label ((block_eq apart hz hx).trans (block_eq apart hz hy).symm)
  intro j V
  by_cases wide : ∃ x ∈ V, Interior r (blockAt Z x) j
  · obtain ⟨x,hx,wide⟩ := wide
    refine .inl ⟨blockAt Z x,genuine wide,?_⟩
    intro y hy
    by_cases same : blockAt Z x = blockAt Z y
    · rw [same]; exact inside Z y
    have by' : Bounds r (blockAt Z y) j := hy.2 ▸ bnd y
    apply False.elim (separated wide by' _)
    rcases le_total x y with h|h
    · exact mono.imp (fun m => inc m hx.1 hy.1 h same) (fun m => dec m hx.1 hy.1 h same)
    · exact Or.symm (mono.imp (fun m => inc m hy.1 hx.1 h (Ne.symm same))
        (fun m => dec m hy.1 hx.1 h (Ne.symm same)))
  · have small (x : ℝ) (hx : x ∈ V) : j ≤ r x ∧ r x ≤ j+1 := by
      have bx : Bounds r (blockAt Z x) j := hx.2 ▸ bnd x
      exact (bx.2.2.resolve_right fun bad => wide ⟨x,hx,bad⟩) x (inside Z x)
    right
    rintro ⟨x,hx,hy⟩
    have a := (small x hx).1
    have b := (small _ hy).2
    rw [stepClip _ hx.1 hy.1] at b
    omega

end MISR.Integration.Destination.Native
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Returns

theorem zonePartitionClip {s : ℕ} {p : Slice s} (mv : Truncated p) (reg : LocalRows p.1) (Z : Set (Set ℝ))
    (sub : ∀ z ∈ Z, z ⊆ p.2) (conv : ∀ z ∈ Z, z.OrdConnected)
    (apart : ∀ z ∈ Z, ∀ u ∈ Z, ∀ x ∈ z, x ∈ u → z = u) :
    ∃ T : Fin s → Set ℝ, Partition p T ∧
      (∀ z ∈ Z, ∀ x ∈ z, ∀ y ∈ z, ∃ j, x ∈ T j ∧ y ∈ T j) ∧
      ∀ j, (∃ z ∈ Z, T j ⊆ z) ∨ ¬∃ x ∈ T j, p.1.h (p.1.h x) ∈ T j := by
  obtain ⟨P,ord,bd,constant,good⟩ := firstTilesClip mv reg Z sub conv apart
  have whole := mv.1
  let T := fun j : Fin s => {x ∈ p.2 | P x = j.val}
  refine ⟨T,⟨fun _ _ h => h.1,?_,?_⟩,?_,fun j => good j.val⟩
  · intro j
    constructor
    rintro x hx y hy z ⟨le,ge⟩
    obtain ⟨u,ux⟩ := hx
    obtain ⟨v,vy⟩ := hy
    have m := whole.out u v (show z ∈ Set.Icc x y from ⟨le,ge⟩)
    refine ⟨m,?_⟩
    rcases ord with inc|dec
    · exact Nat.le_antisymm ((inc m v ge).trans vy.le) (ux.ge.trans (inc u m le))
    · exact Nat.le_antisymm ((dec u m le).trans ux.le) (vy.ge.trans (dec m v ge))
  · intro x hx
    exact ⟨⟨_,bd x hx⟩,⟨hx,rfl⟩,fun _ h => Fin.ext h.2.symm⟩
  · intro z hz x hx y hy
    exact ⟨⟨_,bd x (sub z hz hx)⟩,⟨sub z hz hx,rfl⟩,
      ⟨sub z hz hy,constant z hz y hy x hx⟩⟩

end MISR.Integration.Destination.Native
