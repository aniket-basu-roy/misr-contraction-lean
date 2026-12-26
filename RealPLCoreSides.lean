module
public import Lax610153Proofs.BlockTrimming
@[expose] public section

/-! Keep every complete block of the domain itself. A partial block
has a witness outside the domain on its left or its right. Each of
those two directions identifies at most one block, even when the
domain contains neither of its endpoints. -/
namespace MISR.Integration.RealPL
open Lax610153.Returns Lax610153Proofs

def core (h : ℝ ≃o ℝ) (n : ℝ → ℤ) (s : ℕ) (r : Fin s) (I : Set ℝ) : Set ℝ :=
  {x | block h n s r x ⊆ I}

variable {h : ℝ ≃o ℝ} {n : ℝ → ℤ} {s : ℕ} {r : Fin s} {I : Set ℝ} {x y : ℝ}

theorem core_subset : core h n s r I ⊆ I :=
  fun x hx => hx (block_partition_at r x).1

theorem core_closed (hx : x ∈ core h n s r I) : block h n s r x ⊆ core h n s r I := by
  intro y hy
  change block h n s r y ⊆ I
  rw [← (block_partition_at r x).2 y hy]
  exact hx

theorem core_fixed (inside : x ∈ I) (fixed : h x = x) : x ∈ core h n s r I := by
  change block h n s r x ⊆ I
  simpa only [block,if_pos fixed,Set.singleton_subset_iff] using inside

theorem core_interval (num : Numbering h n) (r : Fin s) (cv : I.OrdConnected) :
    (core h n s r I).OrdConnected := by
  constructor
  rintro x hx z hz y ⟨xy,yz⟩ t ht
  have self : y ∈ block h n s r y := (block_partition_at r y).1
  have bc := block_interval num (Nat.zero_le r.val |>.trans_lt r.isLt) r y
  rcases le_total t x with tx|xt
  · have eq := (block_partition_at r y).2 x (bc.out ht self ⟨tx,xy⟩)
    exact hx (eq ▸ ht : t ∈ block h n s r x)
  rcases le_total z t with zt|tz
  · have eq := (block_partition_at r y).2 z (bc.out self ht ⟨yz,zt⟩)
    exact hz (eq ▸ ht : t ∈ block h n s r z)
  exact cv.out (core_subset hx) (core_subset hz) ⟨xt,tz⟩

/-- `false` records an escape to the left, `true` one to the right. -/
def escapes (h : ℝ ≃o ℝ) (n : ℝ → ℤ) (s : ℕ) (r : Fin s)
    (I : Set ℝ) (b : Bool) (x : ℝ) : Prop :=
  x ∈ I ∧ ∃ t ∈ block h n s r x, t ∉ I ∧ (if b then x ≤ t else t ≤ x)

theorem escapes_iff : (∃ b, escapes h n s r I b x) ↔
    x ∈ I ∧ x ∉ core h n s r I := by
  constructor
  · rintro ⟨_,hx,t,ht,out,_⟩
    exact ⟨hx,fun whole => out (whole ht)⟩
  · rintro ⟨hx,no⟩
    obtain ⟨t,ht,out⟩ := Set.not_subset.mp (show ¬ block h n s r x ⊆ I from no)
    rcases le_total t x with tx|xt
    · exact ⟨false,hx,t,ht,out,tx⟩
    · exact ⟨true,hx,t,ht,out,xt⟩

private theorem escapes_le (num : Numbering h n) (cv : I.OrdConnected)
    {b : Bool} (hx : escapes h n s r I b x) (hy : escapes h n s r I b y) (xy : x ≤ y) :
    block h n s r x = block h n s r y := by
  have bc := block_interval num (Nat.zero_le r.val |>.trans_lt r.isLt) r
  obtain ⟨xi,u,hu,uo,sx⟩ := hx
  obtain ⟨yi,v,hv,vo,sy⟩ := hy
  cases b
  · have vx : v ≤ x := le_of_not_gt (fun xv => vo (cv.out xi yi ⟨xv.le,sy⟩))
    exact ((block_partition_at r y).2 x
      ((bc y).out hv (block_partition_at r y).1 ⟨vx,xy⟩)).symm
  · have yu : y ≤ u := le_of_not_gt (fun uy => uo (cv.out xi yi ⟨sx,uy.le⟩))
    exact (block_partition_at r x).2 y
      ((bc x).out (block_partition_at r x).1 hu ⟨xy,yu⟩)

theorem escapes_eq (num : Numbering h n) (cv : I.OrdConnected)
    {b : Bool} (hx : escapes h n s r I b x) (hy : escapes h n s r I b y) :
    block h n s r x = block h n s r y := by
  rcases le_total x y with xy|yx
  · exact escapes_le num cv hx hy xy
  · exact (escapes_le num cv hy hx yx).symm

end MISR.Integration.RealPL
