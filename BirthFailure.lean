module
public import BirthWindow
@[expose] public section

/-! A one-row cycle with a nonempty native grid and a physical jump. -/
namespace MISR.Integration.Destination.Native.Model
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Returns
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

noncomputable section
open Lax610153.StripFamily (protectedPairs)
namespace Window
variable {s m : ℕ} (w : Window s) (pos : 0 < m) (v : ℕ)

theorem atBase {x : Tick} (hx : x ∈ w.C.base) : x = pin true (time x) :=
  Prod.ext (Prod.ext hx.1 rfl) hx.2.1

def chart (pos : 0 < m) (v : ℕ) : RowChart m v (layer pos w.t v) w.C where
  slot := 0
  book := book pos w.t v
  stored := ⟨rfl,fun _ _ => Iff.rfl⟩
  coord := time
  len := rfl
  live _ _ := trivial
  row := by
    intro x hx j _
    change pin false (time x) = other x
    exact congrArg other (w.atBase hx).symm
  turn := by
    intro x hx y hy eq
    change turn (x,other y)
    refine ⟨time x,.inl (Prod.ext (w.atBase hx) ?_)⟩
    rw [w.atBase hy]
    change pin false (time y) = pin false (time x+1)
    exact congrArg _ eq

def rows (pos : 0 < m) (v : ℕ) : Rows m v (layer pos w.t v) w.M :=
  fun C h => (show C = w.C from h).symm ▸ w.chart pos v

theorem narrow : ∀ C hc, Narrow (w.rows pos v C hc).book := by
  intro C hc
  have eq : C = w.C := hc
  subst C
  exact fun _ => Nat.le_refl _

theorem first : piece w.p (arrow w.t).1 (arrow w.t).2 :=
  .inl ⟨pin true w.t,⟨⟨rfl,rfl,w.a⟩,w.a⟩,0,Nat.zero_lt_one,
    pin true (w.t+1),⟨⟨rfl,rfl,w.b⟩,w.b⟩,0,Nat.zero_lt_one,.inr ⟨rfl,rfl,rfl⟩,rfl,rfl⟩

theorem protectedFirst :
    moved w.F (protectedPairs w.M) (arrow w.t).1 (arrow w.t).2 :=
  ⟨_,_,⟨rfl,(lt_add_one w.t).le⟩,⟨rfl,le_rfl⟩,
   .inr ⟨w.C,Set.mem_singleton _,0,w.zeroIn,w.first⟩⟩

theorem matchF : Lax610153.Copies.PartialMatching w.F :=
  ⟨fun _ _ _ a b => a.1.symm.trans b.1,fun _ _ _ a b => a.1.trans b.1.symm⟩

theorem labelOne (hm : 1 < m) :
    (sys pos w.t).label (arrow w.t) = 1 := by
  have a : (grid w.t).Own 0 w.t := by
    simpa only [grid,Nat.cast_zero,add_zero] using (grid w.t).endpoint 0
  have b : (grid w.t).Own 1 (w.t+1) := by
    simpa only [grid,Nat.cast_one] using (grid w.t).endpoint 1
  exact congrArg₂ max ((sys pos w.t).owner_pin (b:=()) true pos a)
    ((sys pos w.t).owner_pin (b:=()) false hm b)

theorem permittedFirst (hm : 1 < m) (lo : 1 < v) (hi : v < m) :
    ∃ R : Opened.Run (sys pos w.t), R.path = [arrow w.t] ∧ R.permits v := by
  have a : (grid w.t).Own 0 w.t := by
    simpa only [grid,Nat.cast_zero,add_zero] using (grid w.t).endpoint 0
  let R : Opened.Run (sys pos w.t) := ⟨(),w.t,a,0,1,by decide,hm,false⟩
  refine ⟨R,rfl,v,hi,rfl,Nat.ne_of_gt (by exact Nat.zero_lt_of_lt lo),?_⟩
  change Opened.zone m v 0 = Opened.zone m v 1
  change Opened.zone m v 0 = Opened.zone m v 0 + (if 1 % m = v then 1 else 0)
  rw [Nat.mod_eq_of_lt hm,if_neg (Nat.ne_of_lt lo),Nat.add_zero]

theorem impossible (lt : m < s) (P : Versions m) (label : ℕ) :
    ¬ Tracked (w.rows pos v) w.F (arrow w.t).1 (arrow w.t).2 P label := by
  intro h
  have cold := ((tracked_iff w.regAll (w.narrow pos v) lt).mp h).2 w.p (Set.mem_singleton _)
    w.moving w.noGap _ _ ⟨rfl,(lt_add_one w.t).le⟩ ⟨rfl,le_rfl⟩ w.first
  exact Bool.false_ne_true cold.symm

theorem deleted (lt : m < s) {Z : Split w.F w.D}
    (fit : Fitted (w.rows pos v) w.division Z) :
    ¬protectedPairs (Z.next w.M) (arrow w.t).1 (arrow w.t).2 := by
  rintro (⟨a,b,ax,by',old|⟨p,hp,kp⟩⟩ | ⟨C,⟨q,hq,_⟩,_⟩)
  · exact old
  · have eq : p = w.p := hp.1
    subst p
    rw [ax.1,by'.1] at kp
    have cold := (opened_cold_iff fit w.opened w.moving w.noGap w.regular
      (w.narrow pos v _ _) lt w.first).mp kp
    exact Bool.false_ne_true cold.symm
  · exact w.opened.2 ((show q = w.p from hq.1) ▸ hq.2)

/-- The very same edge is lost for all ranks 2,...,m-1. Each such
rank permits its actual native jump. The division admits fitted splits. -/
theorem failedRecovery (lt : m < s) (lo : 1 < v) (hi : v < m) :
    moved w.F (protectedPairs w.M) (arrow w.t).1 (arrow w.t).2 ∧
    (sys pos w.t).family () = voters m ∧ (sys pos w.t).label (arrow w.t) = 1 ∧
    (∃ R : Opened.Run (sys pos w.t), R.path = [arrow w.t] ∧ R.permits v) ∧
    (∀ P label, ¬ Tracked (w.rows pos v) w.F (arrow w.t).1 (arrow w.t).2 P label) ∧
    (∃ Z, Fitted (w.rows pos v) w.division Z) ∧
    (∀ Z, Fitted (w.rows pos v) w.division Z →
      ¬protectedPairs (Z.next w.M) (arrow w.t).1 (arrow w.t).2) :=
  ⟨w.protectedFirst,rfl,w.labelOne pos (lo.trans hi),w.permittedFirst pos v (lo.trans hi) lo hi,
    w.impossible pos v lt,fittedSplit (w.rows pos v) w.regAll w.division w.classified,
    fun _ => w.deleted pos v lt⟩
end Window
end
end MISR.Integration.Destination.Native.Model
