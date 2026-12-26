module
public import PartialGeometry
@[expose] public section
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {s : ℕ} {p : Slice s} {T : Fin s → Set ℝ}

theorem adjacentTileClip (reg : LocalRows p.1) (partn : Partition p T)
    {e f : Tick × Tick} {j k : Fin s}
    (prev : edges p.1 (part p.1 (T j)) e.1 e.2)
    (next : edges p.1 (part p.1 (T k)) f.1 f.2) (conn : flip e.2 = f.1) : j = k := by
  obtain ⟨x,hx,a,ha,h⟩ := edge_position (Or.symm prev)
  obtain ⟨y,hy,b,hb,g⟩ := edge_position next
  have same := congrArg Prod.fst conn
  obtain ⟨_,rfl⟩ := reg.unique a ha b hb x hx.1 y hy.1 (h.trans (same.trans g.symm))
  exact (partn.2.2 _ (partn.1 _ hx.2)).unique hx.2 hy.2

theorem commonTileClip (reg : LocalRows p.1) (partn : Partition p T)
    {w : Word Tick} (sw : Switches flip w) (ke : ∀ e ∈ w, kept p T e.1 e.2) :
    ∃ j, ∀ e ∈ w, edges p.1 (part p.1 (T j)) e.1 e.2 := by
  induction w with
  | nil => exact ⟨p.1.shift,by simp⟩
  | cons e w ih =>
    obtain ⟨j,hj⟩ := ke e (by simp)
    cases w with
    | nil => exact ⟨j,by simpa only [List.mem_singleton,forall_eq] using hj⟩
    | cons f v =>
      obtain ⟨k,all⟩ := ih sw.2 (fun u hu => ke u (List.mem_cons_of_mem _ hu))
      have same := adjacentTileClip (e:=e) (f:=f) reg partn hj (all f (by simp)) sw.1
      subst k
      refine ⟨j,?_⟩
      intro g hg
      rcases List.mem_cons.mp hg with rfl|tail
      · exact hj
      · exact all _ tail

end MISR.Integration.Destination.Native
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {s n m i : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
  {p : Slice s} {V : Set ℝ}

namespace Short
variable {C : Cycle s}

private theorem diffClip (x : Tick) : other x ≠ x := by
  intro h
  have bad := congrArg Prod.snd h
  change (!x.2) = x.2 at bad
  cases hx : x.2 <;> simp [hx] at bad

open scoped Classical in
theorem forwardClip (reg : LocalRows C) {j : ℕ} (hj : j < C.len) {x : Tick} (hx : x ∈ C.base) :
    cost C V (C.row j x) = if C.h (time x) ∈ V then 1 else 0 := by
  suffices h : enabled C V (C.row j x) ↔ C.h (time x) ∈ V by simp only [cost,h]
  constructor
  · rintro ⟨y,hy,k,hk,⟨eq,g⟩|⟨eq,g⟩⟩
    · have proj := congrArg Prod.fst eq
      obtain ⟨rfl,rfl⟩ := reg.unique k hk j hj y hy x hx proj
      exact g
    · have proj := congrArg Prod.fst eq
      obtain ⟨rfl,rfl⟩ := reg.unique k hk j hj y hy x hx proj
      exact (diffClip _ eq).elim
  · exact fun g => ⟨x,hx,j,hj,.inl ⟨rfl,g⟩⟩

open scoped Classical in
theorem reverseClip (reg : LocalRows C) {j : ℕ} (hj : j < C.len) {x : Tick} (hx : x ∈ C.base) :
    cost C V (other (C.row j x)) = if C.h.symm (time x) ∈ V then 1 else 0 := by
  suffices h : enabled C V (other (C.row j x)) ↔ C.h.symm (time x) ∈ V by simp only [cost,h]
  constructor
  · rintro ⟨y,hy,k,hk,⟨eq,g⟩|⟨eq,g⟩⟩
    · have proj := congrArg Prod.fst eq
      obtain ⟨rfl,rfl⟩ := reg.unique k hk j hj y hy x hx proj
      exact (diffClip _ eq.symm).elim
    · have proj := congrArg Prod.fst eq
      obtain ⟨rfl,rfl⟩ := reg.unique k hk j hj y hy x hx proj
      exact g
  · exact fun g => ⟨x,hx,j,hj,.inr ⟨rfl,g⟩⟩

theorem stepClip (a : RowChart m i L C) (reg : LocalRows C)
    (short : ¬ ∃ x ∈ V, C.h (C.h x) ∈ V) {u v : Tick}
    (ar : arc C (part C V) u v) :
    Pay C V a.book.F u v ∧ Pay C V a.book.F v u := by
  obtain ⟨x,hx,j,hj,y,hy,k,hk,act,rfl,rfl⟩ := ar
  have sy : a.book.F (other (C.row k y), C.row j x) = a.book.F (C.row j x,other (C.row k y)) :=
    a.book.fswap (C.row j x,other (C.row k y))
  have dbl : flip (other (C.row k y)) = C.row k y := twice _
  have op : flip (C.row j x) = other (C.row j x) := rfl
  unfold Pay
  rw [sy,dbl,op,forwardClip reg hk hy.1,forwardClip reg hj hx.1,reverseClip reg hk hy.1,reverseClip reg hj hx.1]
  have len := a.len
  rcases act with ⟨lt,h,rfl⟩|⟨last,land,rfl⟩
  · subst y
    have cold : a.book.F (C.row j x,other (C.row (j+1) x)) = false := by
      apply a.book.cold
      refine ⟨a.coord x,trivial,a.live x hx.1,j,by omega,.inl ⟨?_,?_⟩⟩
      · rw [a.row _ hx.1 j hj]; exact (twice _).symm
      · exact (a.row _ hx.1 _ hk).symm
    simp only [cold,Bool.false_eq_true,↓reduceIte,Nat.zero_add,le_refl,and_self]
  · have ej : j = (L.rows a.slot).d := by omega
    subst j
    have hot := a.book.hot _ (a.turn x hx.1 y hy.1 land)
    have fx : C.h (time x) ∈ V := land ▸ hy.2
    have by' : C.h.symm (time y) ∈ V := by rw [land,C.h.symm_apply_apply]; exact hx.2
    have fy : C.h (time y) ∉ V := fun h => short ⟨time x,hx.2,by rw [← land]; exact h⟩
    have bx : C.h.symm (time x) ∉ V :=
      fun h => short ⟨_,h,by rw [C.h.apply_symm_apply]; exact fx⟩
    simp only [hot,↓reduceIte,if_pos fx,if_pos by',if_neg fy,if_neg bx,Nat.add_zero,
      le_refl,and_self]

theorem countClip (a : RowChart m i L C) (reg : LocalRows C)
    (short : ¬ ∃ x ∈ V, C.h (C.h x) ∈ V) {w : Word Tick} (sw : Switches flip w)
    (each : ∀ e ∈ w, edges C (part C V) e.1 e.2) :
    hits a.book.F w ≤ 1 := by
  cases w with
  | nil => exact Nat.zero_le _
  | cons e w =>
    apply le_trans (pay_hits (C:=C) (V:=V) sw (fun z hz =>
      (each z hz).elim (fun h => (stepClip a reg short h).1) (fun h => (stepClip a reg short h).2)) e w rfl)
    unfold cost
    split <;> decide
end Short

theorem shortLiftClip (a : RowChart m i L p.1) (reg : LocalRows p.1)
    (short : ¬ ∃ x ∈ V, p.1.h (p.1.h x) ∈ V) {w : Word Tick} (sw : Switches flip w)
    (each : ∀ e ∈ w, edges p.1 (part p.1 V) e.1 e.2) : L.offer w :=
  a.book.native_offer a.stored ⟨sw,fun f hf =>
    a.book.forget (a.arcOfEdge (W:=V) (each f hf)),.inl (Short.countClip a reg short sw each)⟩
end MISR.Integration.Destination.Native
