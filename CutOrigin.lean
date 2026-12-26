module
public import CutBase
public import CutRun
@[expose] public section

namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Opened (Run zone zone_iff zone_mono)

variable {s n m i : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {p : Slice s} {a : RowChart m i L p.1}

/-- Only local incidence and coordinates. Full uncut runs may cross any
number of forbidden boundaries. No source permission is required. -/
structure Origin (p : Slice s) (a : RowChart m i L p.1) where
  b : a.book.K
  rank : ℕ
  valid : rank < (a.book.system.family b).size
  who : (a.book.system.family b).atIdx rank = i
  enabled : rank ≠ a.book.system.omitted b
  idx : ℝ → ℕ
  bound : ∀ t ∈ p.2, idx t < s
  order : MonotoneOn idx p.2 ∨ AntitoneOn idx p.2
  pin : ∀ x ∈ part p.1 p.2,
    a.book.system.owner (p.1.row (L.rows a.slot).d x) = idx (time x) ∧
    a.book.system.owner (other (p.1.row 0 x)) = idx (time x)
  unitStep : ∀ x ∈ p.2, ∀ y ∈ p.2, y = p.1.h x →
    idx x + 1 = idx y ∨ idx y + 1 = idx x
  rest : (Tick × Tick) → Word Tick
  locate : ∀ e : Tick × Tick, piece p e.1 e.2 →
    ∃ Q : Run a.book.system, Q.b = b ∧ ∃ pre, Q.path = pre ++ rest e
  advance : ∀ e : Tick × Tick, piece p e.1 e.2 → ∃ tail, rest e = e :: tail ∧
    ∀ f : Tick × Tick, piece p f.1 f.2 → flip e.2 = f.1 → rest f = tail

def kept (p : Slice s) (cell : Fin s → Set ℝ) (x y : Tick) :=
  ∃ j, edges p.1 (part p.1 (cell j)) x y

namespace Origin
variable (o : Origin p a)

def group (t : ℝ) := zone (a.book.system.family o.b).size o.rank (o.idx t)
def tile (j : Fin s) : Set ℝ := {t ∈ p.2 | o.group t = j.val}

theorem zone_le (d k t : ℕ) : zone d k t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih => rw [zone]; split <;> omega

theorem unique (t : ℝ) (ht : t ∈ p.2) : ∃! j, t ∈ o.tile j := by
  have lt : o.group t < s := (zone_le _ _ _).trans_lt (o.bound t ht)
  exact ⟨⟨_,lt⟩,⟨ht,rfl⟩,fun _ h => Fin.ext h.2.symm⟩

theorem convex (hc : p.2.OrdConnected) (j : Fin s) : (o.tile j).OrdConnected := by
  constructor
  rintro x hx y hy z ⟨xz,zy⟩
  have hz : z ∈ p.2 := hc.out hx.1 hy.1 ⟨xz,zy⟩
  have same := hx.2.trans hy.2.symm
  refine ⟨hz,Eq.trans ?_ hy.2⟩
  rcases o.order with inc|dec
  · exact Nat.le_antisymm (zone_mono _ _ (inc hz hy.1 zy))
      (same.ge.trans (zone_mono _ _ (inc hx.1 hz xz)))
  · exact Nat.le_antisymm ((show o.group z ≤ o.group x from
      zone_mono _ _ (dec hx.1 hz xz)).trans same.le) (zone_mono _ _ (dec hz hy.1 zy))

theorem follow {e : Tick × Tick} {v : Word Tick}
    (sw : Switches flip (e :: v)) (edges : ∀ f ∈ e :: v, piece p f.1 f.2) :
    ∃ tail, o.rest e = (e :: v) ++ tail := by
  induction v generalizing e with
  | nil =>
    obtain ⟨tail,eq,_⟩ := o.advance e (edges e (by simp))
    exact ⟨tail,eq⟩
  | cons f v ih =>
    obtain ⟨tail,eq,next⟩ := o.advance e (edges e (by simp))
    obtain ⟨t,et⟩ := ih (e:=f) sw.2 (fun g hg => edges g (List.mem_cons_of_mem _ hg))
    exact ⟨t,by rw [eq,← next f (edges f (by simp)) sw.1,et]; rfl⟩

def cut (x y : Tick) := a.book.F (x,y) = true ∧
  a.book.system.label (x,y) % (a.book.system.family o.b).size = o.rank

theorem step_iff {x y : ℝ} (hx : x ∈ p.2) (hy : y ∈ p.2) (h : y = p.1.h x) :
    o.group x = o.group y ↔ max (o.idx x) (o.idx y) %
      (a.book.system.family o.b).size ≠ o.rank := by
  have up (l r : ℕ) (e : l+1 = r) :
      zone (a.book.system.family o.b).size o.rank l =
      zone (a.book.system.family o.b).size o.rank r ↔
      r % (a.book.system.family o.b).size ≠ o.rank := by
    rw [zone_iff (by omega : l ≤ r)]
    exact ⟨fun g => g r (by omega) le_rfl,
      fun g j lt le => by rw [show j = r by omega]; exact g⟩
  rcases o.unitStep x hx y hy h with e|e
  · rw [max_eq_right (by omega : o.idx x ≤ o.idx y)]
    exact up _ _ e
  · rw [max_eq_left (by omega : o.idx y ≤ o.idx x),eq_comm]
    exact up _ _ e

theorem cut_swap (x y : Tick) : o.cut x y ↔ o.cut y x := by
  have e := a.book.fswap (x,y)
  change a.book.F (y,x) = a.book.F (x,y) at e
  simp only [cut,e,Opened.System.label,max_comm]

theorem testArc {x y : Tick} {W : Set ℝ} (sub : W ⊆ p.2)
    (edge : arc p.1 (part p.1 W) x y) :
    ∃ t ∈ W, ∃ u ∈ W, (o.group t = o.group u ↔ ¬o.cut x y) ∧
      ∀ V : Set ℝ, t ∈ V → u ∈ V → arc p.1 (part p.1 V) x y := by
  obtain ⟨v,hv,j,hj,w,hw,k,hk,st,rfl,rfl⟩ := edge
  refine ⟨time v,hv.2,time w,hw.2,?_,fun _ x y =>
    ⟨v,⟨hv.1,x⟩,j,hj,w,⟨hw.1,y⟩,k,hk,st,rfl,rfl⟩⟩
  have len := a.len
  rcases st with ⟨lt,eq,rfl⟩ | ⟨last,eq,rfl⟩
  · subst w
    have cold : a.book.F (p.1.row j v,other (p.1.row (j+1) v)) = false := by
      apply a.book.cold
      refine ⟨a.coord v,trivial,a.live v hv.1,j,by omega,.inl ⟨?_,?_⟩⟩
      · rw [a.row _ hv.1 j hj]; exact (twice _).symm
      · exact (a.row _ hv.1 _ hk).symm
    simp [cut,cold]
  · have ej : j = (L.rows a.slot).d := by omega
    subst j
    have hot := a.book.hot _ (a.turn v hv.1 w hw.1 eq)
    rw [o.step_iff (sub hv.2) (sub hw.2) eq]
    simp only [cut,hot,true_and,Opened.System.label,(o.pin v ⟨hv.1,sub hv.2⟩).1,
      (o.pin w ⟨hw.1,sub hw.2⟩).2]

theorem keep_iff {x y : Tick} (e : piece p x y) :
    kept p o.tile x y ↔ ¬o.cut x y := by
  constructor
  · rintro ⟨j,g|g⟩
    · obtain ⟨_,ht,_,hu,eq,_⟩ := o.testArc (W:=o.tile j) (fun _ h => h.1) g
      exact eq.mp (ht.2.trans hu.2.symm)
    · obtain ⟨_,ht,_,hu,eq,_⟩ := o.testArc (W:=o.tile j) (fun _ h => h.1) g
      exact (o.cut_swap x y).not.mpr (eq.mp (ht.2.trans hu.2.symm))
  · intro safe
    rcases e with g|g
    · obtain ⟨t,ht,u,hu,eq,ar⟩ := o.testArc (W:=p.2) Set.Subset.rfl g
      obtain ⟨j,hj,_⟩ := o.unique t ht
      exact ⟨j,.inl (ar _ hj ⟨hu,(eq.mpr safe).symm.trans hj.2⟩)⟩
    · obtain ⟨t,ht,u,hu,eq,ar⟩ := o.testArc (W:=p.2) Set.Subset.rfl g
      obtain ⟨j,hj,_⟩ := o.unique t ht
      exact ⟨j,.inr (ar _ hj ⟨hu,(eq.mpr ((o.cut_swap x y).not.mp safe)).symm.trans hj.2⟩)⟩

theorem legal {w : Word Tick} (sw : Switches flip w)
    (g : ∀ e ∈ w, kept p o.tile e.1 e.2) : L.offer w := by
  have all : ∀ e ∈ w, piece p e.1 e.2 := by
    intro e he
    obtain ⟨j,hj⟩ := g e he
    exact edges_weaken (fun _ h => ⟨h.1,h.2.1⟩) hj
  cases w with
  | nil => exact .inl rfl
  | cons e w =>
    obtain ⟨Q,eq,pre,loc⟩ := o.locate e (all e (by simp))
    obtain ⟨tail,endp⟩ := o.follow sw all
    rw [endp] at loc
    have offered := Q.offer_of_safe (k:=o.rank) (by rw [eq]; exact o.valid)
      (by rw [eq]; exact o.enabled) (u:=e::w) ⟨pre,tail,loc⟩
      (by
        intro f hf hot
        rw [eq]
        exact fun bad => (o.keep_iff (all _ hf)).mp (g _ hf) ⟨hot,bad⟩)
    rw [eq,o.who] at offered
    exact a.book.native_offer a.stored ⟨sw,fun f hf =>
      a.book.forget (a.arcOfEdge (W:=p.2) (all f hf)),.inr offered⟩

end Origin
end MISR.Integration.Destination.Native
