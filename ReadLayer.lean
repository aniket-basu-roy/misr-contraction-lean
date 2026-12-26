module
public import NativeBridge
public import Lax610153.StripSchedule
@[expose] public section

namespace MISR.Integration
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {k n : ℕ} {mate : Tick → Option Tick}
    {L : ℕ → Layer ℝ (Set Cell) ℝ n mate}

/-- Only edge-level incidence and row correspondence. No condition on the
length of a formal certified walk or on how many versions certify it. -/
structure Reads (L : ℕ → Layer ℝ (Set Cell) ℝ n mate) (v : ℕ)
    (A : Lax610153.StripFamily.Layer (s k)) : Prop where
  paths : ∀ x y, A.path x y → (L v).Primitive x y ∧ (L v).pathOnly x.1
  cycles : ∀ d ∈ A.rings, ∃ j t, ((L v).rows j).dom t ∧ d.len = ((L v).rows j).d + 1

variable {A : Lax610153.StripFamily.Layer (s k)} {v : Fin (m k)}

theorem Reads.path_word (h : Reads L v.val A) {a : ℕ → Tick} {d : ℕ}
    (f : follows A.path d a) :
    oldOffers L v.val (rowWord (matchOf mate) (fun i => other (a i)) d) := by
  let p := fun i => other (a i)
  have step (i : ℕ) (hi : i < d) :
      (L v.val).Primitive (flip (p i)) (p (i+1)) ∧ (L v.val).pathOnly (flip (p i)).1 := by
    rw [show flip (p i) = a i from twice (a i)]
    exact h.paths _ _ (f i hi)
  have sw := switches_of_follows (outward_follows (M:=matchOf mate) (c:=p) (d:=d)
    flip_flip (fun i hi => ⟨(step i hi).1.used,(step i hi).1.reverse.used⟩) false)
  apply (L v.val).read_offer sw
  intro e he
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  exact step i (List.mem_range.mp hi)

/-- Arbitrary formal returns are used only for one snapshot. Their
s-fold allowance is paid here exactly once. -/
theorem Reads.raw_cap (h : Reads L v.val A)
    (D : Catalog (m k) L) (history : Staggered (Set Cell) ℝ (m k) (oldOffers L))
    (hs : 0 < s k) (x : Tick) (d : ℕ) (cert : Lax610153.StripFamily.certified A x d) :
    d ≤ s k * 2^(m k) := by
  obtain ⟨a,_,walk|⟨R,mem,limit,_⟩⟩ := cert
  · let V : Versions (m k) := ⟨1,fun _ => v.val,by intro a b ha hb _; omega,fun _ _ => v.isLt⟩
    have cap := history.bound V _ (show 0 < 1 by decide) (fun _ _ => h.path_word walk)
    simp only [V,rowWord,List.length_map,List.length_range] at cap
    exact (Nat.le_succ _).trans (cap.trans ((Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)).trans
      (Nat.le_mul_of_pos_left _ hs)))
  · obtain ⟨j,t,live,len⟩ := h.cycles R mem
    rw [len] at limit
    exact limit.trans (Nat.mul_le_mul_left _ ((strip_cap D history v j t live).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))

end MISR.Integration
