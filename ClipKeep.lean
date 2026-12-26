module
public import BirthResult
@[expose] public section

/-! The clipped translation admits a single unrestricted piece.
The initial witness t is selected in the first coarse elementary cell,
as in the construction of Model.make. This location is essential. -/
namespace MISR.Integration.Destination.Native.Model
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Returns
open Lax610153.StripFamily (protectedPairs)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

noncomputable section
variable {s m : ℕ}

/-- The cell preceding t lies outside the coarse window. -/
def Window.Leading (w : Window s) := w.t - 1 ∉ w.W

theorem makeLeading (hs : 2 < s) : ∃ w : Window s, w.Leading := by
  obtain ⟨n,num⟩ := return_numbering unitMap
  let r : Fin s := ⟨0,by omega⟩
  obtain ⟨I,interval,_,cover,next,_,first⟩ := moving_block_rows num r moves
  obtain ⟨t,ht⟩ := (interval 0 (by omega)).1
  have h1 : t+1 ∈ I 1 := by
    rw [← next 0 (by omega)]
    exact Set.mem_image_of_mem _ ht
  have h2 : t+1+1 ∈ I 2 := by
    rw [← next 1 hs]
    exact Set.mem_image_of_mem _ h1
  exact ⟨⟨n,num,r,t,(cover _).mpr ⟨0,by omega,ht⟩,(cover _).mpr ⟨1,by omega,h1⟩,
    (cover _).mpr ⟨2,hs,h2⟩⟩,first _ ht⟩

namespace Window
variable (w : Window s) (pos : 0 < m) (v : ℕ)

theorem lower (lead : w.Leading) {x : ℝ} (hx : x ∈ w.W) : w.t < x+1 := by
  rw [← sub_lt_iff_lt_add]
  exact lt_of_not_ge fun small =>
    lead (w.whole.2.1.out hx w.a ⟨small,(sub_le_self _ zero_le_one)⟩)

/-- Every surviving edge sees the true port at or below t and the false
port strictly above t. This covers all auxiliary parameters as well. -/
def side (x : Tick) := x.2 = true ↔ time x ≤ w.t

theorem arcSide (lead : w.Leading) {a b : Tick}
    (h : arc w.C (part w.C w.W) a b) (cap : time b ≤ w.t + 1) :
    w.side a ∧ w.side b := by
  obtain ⟨x,hx,i,_,y,hy,j,_,step,rfl,rfl⟩ := h
  rcases step with ⟨bad,_⟩|⟨_,eq,_⟩
  · change i+1 < 1 at bad
    omega
  change time y = time x + 1 at eq
  change time y ≤ w.t + 1 at cap
  rw [eq] at cap
  have low : time x ≤ w.t := (add_le_add_iff_right 1).mp cap
  have high : w.t < time y := eq.symm ▸ w.lower lead hx.2
  change (x.2 = true ↔ time x ≤ w.t) ∧ ((!y.2) = true ↔ time y ≤ w.t)
  exact ⟨iff_of_true hx.1.2.1 low,
    iff_of_false (by rw [hy.1.2.1]; decide) (not_le.mpr high)⟩

theorem edgeSide (lead : w.Leading) {a b : Tick}
    (h : moved w.F (piece w.p) a b) : w.side a ∧ w.side b := by
  obtain ⟨x,y,⟨rfl,hx⟩,⟨rfl,hy⟩,e⟩ := h
  exact e.elim (fun u => w.arcSide lead u hy) (fun u => (w.arcSide lead u hx).symm)

theorem conflict {x : Tick} (h : w.side x) (g : w.side (flip x)) : False := by
  have bad : x.2 = true ↔ (!x.2) = true := h.trans g.symm
  cases hx : x.2 <;> simp [hx] at bad

theorem short (lead : w.Leading) {u : Word Tick}
    (h : Through w.F (piece w.p) u) : u.length ≤ 1 := by
  match u with
  | [] => exact Nat.zero_le _
  | [_] => exact le_rfl
  | a :: b :: tail =>
    have x := (w.edgeSide lead (h.2 a (by simp))).2
    have y := (w.edgeSide lead (h.2 b (by simp))).1
    exact (w.conflict x (h.1.1.symm ▸ y)).elim

/-- The original interval occupies one slot. All remaining slots are empty. -/
def clip : Split w.F w.D where
  cell p j := if j = w.shift then p.2 else ∅
  inside := by intro p hp j; split <;> simp
  convex := by
    intro p hp j
    split
    · exact (w.division.whole _ hp.1).2.1
    · infer_instance
  cover := by
    intro p hp t ht
    exact ⟨w.shift,by simpa,by intro k hk; by_contra ne; simp [ne] at hk⟩

theorem clipCell (p : Slice s) : w.clip.cell p w.shift = p.2 := if_pos rfl

theorem onePiece : ∃! j, (w.clip.cell w.p j).Nonempty := by
  refine ⟨w.shift,by change (w.clip.cell w.p w.shift).Nonempty; rw [w.clipCell]; exact w.whole.1,?_⟩
  intro k hk
  by_contra ne
  simp [clip,ne] at hk

theorem clipRel (x y : Tick) : w.clip.rel w.M x y ↔ piece w.p x y := by
  constructor
  · intro h
    rcases w.clip.sub w.M h with old | ⟨p,hp,e⟩
    · exact old.elim
    · have eq : p = w.p := hp.1
      exact eq ▸ e
  · exact fun h => .inr ⟨w.p,w.opened,w.shift,by rw [w.clipCell]; exact h⟩

theorem clipSave {x y : Tick} (h : moved w.F (piece w.p) x y) :
    protectedPairs (w.clip.next w.M) x y := by
  obtain ⟨a,b,ax,by',e⟩ := h
  exact .inl ⟨a,b,ax,by',(w.clipRel a b).mpr e⟩

theorem clipLift (lead : w.Leading) {u : Word Tick}
    (h : Through w.F (w.clip.rel w.M) u) :
    u.length ≤ 1 ∧ (layer pos w.t v).offer u := by
  have through : Through w.F (piece w.p) u := by
    refine ⟨h.1,?_⟩
    intro e he
    obtain ⟨x,y,ex,ey,step⟩ := h.2 e he
    exact ⟨x,y,ex,ey,(w.clipRel x y).mp step⟩
  have small := w.short lead through
  refine ⟨small,(w.chart pos v).book.native_offer (w.chart pos v).stored
    ⟨through.1,?_,.inl ?_⟩⟩
  · intro e he
    obtain ⟨a,b,ax,by',g⟩ := through.2 e he
    rw [ax.1,by'.1] at g
    exact (w.chart pos v).book.forget ((w.chart pos v).arcOfEdge (W:=w.W) g)
  · match u with
    | [] => exact Nat.zero_le _
    | [_] => exact le_rfl
    | _ :: _ :: _ => simp at small

theorem fixedFirst :
    protectedPairs (w.clip.next w.M) (arrow w.t).1 (arrow w.t).2 :=
  w.clipSave ⟨_,_,⟨rfl,(lt_add_one w.t).le⟩,⟨rfl,le_rfl⟩,w.first⟩

end Window

/-- One and the same window defeats the old fitted split at every rank
2 to m-1 and admits the unrestricted one-piece repair at every version. -/
theorem clippedRecovery (hs : 2 < s) (pos : 0 < m) (lt : m < s) :
    ∃ w : Window s, w.Leading ∧
      (∃! j, (w.clip.cell w.p j).Nonempty) ∧
      (∀ x y, moved w.F (piece w.p) x y → protectedPairs (w.clip.next w.M) x y) ∧
      protectedPairs (w.clip.next w.M) (arrow w.t).1 (arrow w.t).2 ∧
      (∀ v, ∀ u, Through w.F (w.clip.rel w.M) u →
        u.length ≤ 1 ∧ (layer pos w.t v).offer u) ∧
      (∀ v, 1 < v → v < m → Requires w pos v) := by
  obtain ⟨w,lead⟩ := makeLeading hs
  refine ⟨w,lead,w.onePiece,fun _ _ e => w.clipSave e,w.fixedFirst,
    fun v _ h => w.clipLift pos v lead h,?_⟩
  intro v lo hi
  obtain ⟨p,_,_,run,_,fit,del⟩ := w.failedRecovery pos v lt lo hi
  exact ⟨p,run,fit,del⟩

end
end MISR.Integration.Destination.Native.Model
