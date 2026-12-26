module
public import Singleton

/-!
# Maximal lengths and ties throughout one atom

The old maximum for each version is attained. Consequently a comparison
of the finitely many lengths is equivalent to comparison with *all*
old offers of all versions, including the empty word.
-/
@[expose] public section
namespace MISR.Walk.Overlay
variable {U D P Y : Type} [LE U] [LE D] [LE Y] {N m : Nat}
    {mate : Copy P Y → Option (Copy P Y)} {L : Nat → Layer U P Y N mate}

omit [LE Y] in
theorem MaxOut.unique {M : Matching (Copy P Y)} {off : Word (Copy P Y) → Prop}
    {t : Copy P Y} {a b : Nat} (ha : MaxOut M off t a) (hb : MaxOut M off t b) : a = b := by
  obtain ⟨x,hx,fx,lx⟩ := ha.1
  obtain ⟨y,hy,fy,ly⟩ := hb.1
  exact Nat.le_antisymm (lx ▸ hb.2 x hx fx) (ly ▸ ha.2 y hy fy)

private theorem largest (m : Nat) (pos : 0 < m) (f : Fin m → Nat) :
    ∃ j, ∀ i, f i ≤ f j := by
  induction m with
  | zero => omega
  | succ n ih =>
    by_cases h : 0 < n
    · obtain ⟨j,hj⟩ := ih h (fun i => f i.succ)
      by_cases b : f 0 ≤ f j.succ
      · refine ⟨j.succ,?_⟩
        intro i
        cases i using Fin.cases with
        | zero => exact b
        | succ i => exact hj i
      · refine ⟨0,?_⟩
        intro i
        cases i using Fin.cases with
        | zero => exact Nat.le_refl _
        | succ i => exact Nat.le_trans (hj i) (Nat.le_of_not_ge b)
    · have hn : n = 0 := by omega
      subst n
      exact ⟨0,fun i => by rw [show i = 0 from Fin.ext (by omega)]; exact Nat.le_refl _⟩

namespace Pending
variable (H : Pending D m L)

def best (x : D) (r : Bool) (j : Fin m) : Prop :=
  let t := H.pair.tip r x
  ∃ v, (L j.val).offer v ∧ Follows (matchOf mate) t v ∧
    ∀ k, k < m → ∀ w, (L k).offer w → Follows (matchOf mate) t w → w.length ≤ v.length

theorem best_iff {s : Signature m N} {x : D} (h : H.cell s x) (r : Bool) (j : Fin m) :
    H.best x r j ↔ ∀ k, span s r k L ≤ span s r j L := by
  constructor
  · rintro ⟨v,hv,hf,upper⟩ k
    obtain ⟨w,hw,wf,len⟩ := (H.maximum h k r).1
    rw [← len]
    exact Nat.le_trans (upper k.val k.isLt w hw wf) ((H.maximum h j r).2 v hv hf)
  · intro maxi
    obtain ⟨v,hv,hf,len⟩ := (H.maximum h j r).1
    refine ⟨v,hv,hf,?_⟩
    intro k hk w hw wf
    rw [len]
    exact Nat.le_trans ((H.maximum h ⟨k,hk⟩ r).2 w hw wf) (maxi _)

theorem ties {s : Signature m N} {x y : D} (hx : H.cell s x) (hy : H.cell s y)
    (r : Bool) (j : Fin m) : H.best x r j ↔ H.best y r j :=
  (H.best_iff hx r j).trans (H.best_iff hy r j).symm

theorem common_winner (s : Signature m N) (pos : 0 < m) (r : Bool) :
    ∃ (j : Fin m) (d : Nat), ∀ x, H.cell s x →
      MaxOut (matchOf mate) (L j.val).offer (H.pair.tip r x) d ∧
      H.best x r j ∧
      ∀ k, k < m → ∀ w, (L k).offer w → Follows (matchOf mate) (H.pair.tip r x) w → w.length ≤ d := by
  obtain ⟨j,hj⟩ := largest m pos (fun k => span s r k L)
  exact ⟨j,span s r j L,fun _ hx => ⟨H.maximum hx j r,(H.best_iff hx r j).mpr hj,
    fun k hk w hw wf => Nat.le_trans ((H.maximum hx ⟨k,hk⟩ r).2 w hw wf) (hj _)⟩⟩

end Pending

namespace Boundary
/-- No single second-leg maximum works even at two points with identical
first-leg slot signatures. The opposite leg is indispensable. -/
theorem one_leg_fails :
    ¬ ∃ d, MaxOut (matchOf Boundary.mate) (layers 1).offer (pair.tip true (-1)) d ∧
        MaxOut (matchOf Boundary.mate) (layers 1).offer (pair.tip true 0) d := by
  rintro ⟨d,a,b⟩
  have hd := a.unique (length_off_zero (x:=-1) (by decide) (by decide))
  have he := b.unique length_at_zero
  omega
end Boundary
end MISR.Walk.Overlay
