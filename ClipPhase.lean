module
public import PhaseSplit
public import ClipKeep
@[expose] public section

/-! The same native subdivision theorem, specialized to the earlier
obstruction. The one-piece solution in ClipKeep is an additional
simplification when the clip starts in the leading cell. -/
namespace MISR.Integration.Destination.Native.Model
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Lax610153.StripFamily (protectedPairs)

variable {s m : ℕ} (pos : 0 < m) (t : ℝ) (v : ℕ)
noncomputable def mates (x : Tick) :=
  some (if x.2 then pin false (time x + 1) else pin true (time x - 1))

noncomputable def mount : Mount (book pos t v) where
  addr _ := id
  side _ := false
  paired := mates
  deterministic := by
    intro Q _ e h
    obtain ⟨j,hj,rfl⟩ := Q.singleJump h rfl
    have g : turn (Q.jump j) := jumpTurn pos t Q j hj
    obtain ⟨z,u|u⟩ := g
    · rw [u]; rfl
    · rw [u]
      change some (pin true (z + 1 - 1)) = some (pin true z)
      rw [add_sub_cancel_right]
  seeds := by
    intro b x d hx
    have onto : ∀ y, ∃ z, (grid t).f z = y := fun y => ⟨y-1,sub_add_cancel y 1⟩
    exact (grid t).seed_exists onto hx
  realize := by
    intro Q _ j _
    change True ∧ strip.tip (legAt false Q.rev) (Q.point j) = pin Q.rev (Q.point j) ∧
      strip.tip (!(legAt false Q.rev)) (Q.point j) = pin (!Q.rev) (Q.point j) ∧
      outward (matchOf mates) (strip.entry (Q.point j)) 0 (legAt false Q.rev) =
        (if Q.rev then back [] else [])
    cases Q.rev <;> exact ⟨trivial,rfl,rfl,rfl⟩
  between := fun _ _ _ _ _ _ _ _ _ z lo hi => ⟨z,lo,hi,rfl⟩
  link := by
    intro _ _ _ x y _ _ _ _ g
    change turn (pin true x,pin false y) at g
    obtain ⟨u,h|h⟩ := g
    · have hx : x = u := congrArg time (Prod.mk.inj h).1
      have hy : y = u+1 := congrArg time (Prod.mk.inj h).2
      rw [hx,hy]
      rfl
    · exact (Bool.false_ne_true (congrArg Prod.snd (Prod.mk.inj h).1).symm).elim

theorem Window.phaseRepair (w : Window s) (lo : 1 < v) (hi : v < m) :
    ∃ T : Fin s → Set ℝ, Partition w.p T ∧
      {W | (∃ j, T j = W) ∧ W.Nonempty}.ncard ≤ s ∧
      kept w.p T (arrow w.t).1 (arrow w.t).2 ∧
      ∀ u, Switches flip u → (∀ e ∈ u, kept w.p T e.1 e.2) → (layer pos w.t v).offer u := by
  obtain ⟨T,h,_,count,save,lift⟩ := moving_phases (p:=w.p) (a:=w.chart pos v)
    (mount pos w.t v) w.moving w.regular w.whole
  obtain ⟨Q,path,perm⟩ := w.permittedFirst pos v (lo.trans hi) lo hi
  exact ⟨T,h,count,save _ _ w.first (.inr ⟨Q,perm,by change arrow w.t ∈ Q.path; rw [path]; simp⟩),lift⟩

end MISR.Integration.Destination.Native.Model
