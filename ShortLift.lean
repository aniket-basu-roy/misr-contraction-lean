module
public import BirthResult
@[expose] public section

/-! A piece with no pair of points two return steps apart supports at
most one turn in either direction. The proof uses a binary potential at
each outgoing port, even for one-row strips and auxiliary coordinates. -/
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {s n m i : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
  {p : Slice s} {V : Set ℝ}

namespace Short
variable {C : Cycle s}

def enabled (C : Cycle s) (V : Set ℝ) (z : Tick) :=
  ∃ x ∈ C.base, ∃ j < C.len,
    (C.row j x = z ∧ C.h (time x) ∈ V) ∨
    (other (C.row j x) = z ∧ C.h.symm (time x) ∈ V)

open scoped Classical in
noncomputable def cost (C : Cycle s) (V : Set ℝ) (z : Tick) :=
  if enabled C V z then 1 else 0

private theorem diff (x : Tick) : other x ≠ x := by
  intro h
  have bad := congrArg Prod.snd h
  change (!x.2) = x.2 at bad
  cases hx : x.2 <;> simp [hx] at bad

open scoped Classical in
theorem forward (reg : Regular C) {j : ℕ} (hj : j < C.len) {x : Tick} (hx : x ∈ C.base) :
    cost C V (C.row j x) = if C.h (time x) ∈ V then 1 else 0 := by
  suffices h : enabled C V (C.row j x) ↔ C.h (time x) ∈ V by simp only [cost,h]
  constructor
  · rintro ⟨y,hy,k,hk,⟨eq,g⟩|⟨eq,g⟩⟩
    · have proj := congrArg Prod.fst eq
      obtain ⟨rfl,rfl⟩ := reg.unique k hk j hj y hy x hx proj
      exact g
    · have proj := congrArg Prod.fst eq
      obtain ⟨rfl,rfl⟩ := reg.unique k hk j hj y hy x hx proj
      exact (diff _ eq).elim
  · exact fun g => ⟨x,hx,j,hj,.inl ⟨rfl,g⟩⟩

open scoped Classical in
theorem reverse (reg : Regular C) {j : ℕ} (hj : j < C.len) {x : Tick} (hx : x ∈ C.base) :
    cost C V (other (C.row j x)) = if C.h.symm (time x) ∈ V then 1 else 0 := by
  suffices h : enabled C V (other (C.row j x)) ↔ C.h.symm (time x) ∈ V by simp only [cost,h]
  constructor
  · rintro ⟨y,hy,k,hk,⟨eq,g⟩|⟨eq,g⟩⟩
    · have proj := congrArg Prod.fst eq
      obtain ⟨rfl,rfl⟩ := reg.unique k hk j hj y hy x hx proj
      exact (diff _ eq.symm).elim
    · have proj := congrArg Prod.fst eq
      obtain ⟨rfl,rfl⟩ := reg.unique k hk j hj y hy x hx proj
      exact g
  · exact fun g => ⟨x,hx,j,hj,.inr ⟨rfl,g⟩⟩

def Pay (C : Cycle s) (V : Set ℝ) (F : Classifier Tick) (x y : Tick) :=
  (if F (x,y) then 1 else 0) + cost C V (flip y) ≤ cost C V x

theorem step (a : RowChart m i L C) (reg : Regular C)
    (short : ¬ ∃ x ∈ V, C.h (C.h x) ∈ V) {u v : Tick}
    (ar : arc C (part C V) u v) :
    Pay C V a.book.F u v ∧ Pay C V a.book.F v u := by
  obtain ⟨x,hx,j,hj,y,hy,k,hk,act,rfl,rfl⟩ := ar
  have sy : a.book.F (other (C.row k y), C.row j x) = a.book.F (C.row j x,other (C.row k y)) :=
    a.book.fswap (C.row j x,other (C.row k y))
  have dbl : flip (other (C.row k y)) = C.row k y := twice _
  have op : flip (C.row j x) = other (C.row j x) := rfl
  unfold Pay
  rw [sy,dbl,op,forward reg hk hy.1,forward reg hj hx.1,reverse reg hk hy.1,reverse reg hj hx.1]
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

theorem pay_hits {F : Classifier Tick} {w : Word Tick} (sw : Switches flip w)
    (pay : ∀ e ∈ w, Pay C V F e.1 e.2) :
    ∀ e t, w = e :: t → hits F w ≤ cost C V e.1 := by
  induction w with
  | nil => intro e t eq; contradiction
  | cons e w ih =>
    rintro f t eq
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    have h := pay e (by simp)
    unfold Pay at h
    rw [hits]
    apply le_trans _ h
    apply Nat.add_le_add_left
    cases w with
    | nil => exact Nat.zero_le _
    | cons g v =>
      rw [sw.1]
      exact ih sw.2 (fun z hz => pay z (List.mem_cons_of_mem _ hz)) _ _ rfl

theorem count (a : RowChart m i L C) (reg : Regular C)
    (short : ¬ ∃ x ∈ V, C.h (C.h x) ∈ V) {w : Word Tick} (sw : Switches flip w)
    (each : ∀ e ∈ w, edges C (part C V) e.1 e.2) :
    hits a.book.F w ≤ 1 := by
  cases w with
  | nil => exact Nat.zero_le _
  | cons e w =>
    apply le_trans (pay_hits (C:=C) (V:=V) sw (fun z hz =>
      (each z hz).elim (fun h => (step a reg short h).1) (fun h => (step a reg short h).2)) e w rfl)
    unfold cost
    split <;> decide
end Short

theorem shortLift (a : RowChart m i L p.1) (reg : Regular p.1)
    (short : ¬ ∃ x ∈ V, p.1.h (p.1.h x) ∈ V) {w : Word Tick} (sw : Switches flip w)
    (each : ∀ e ∈ w, edges p.1 (part p.1 V) e.1 e.2) : L.offer w :=
  a.book.native_offer a.stored ⟨sw,fun f hf =>
    a.book.forget (a.arcOfEdge (W:=V) (each f hf)),.inl (Short.count a reg short sw each)⟩
end MISR.Integration.Destination.Native
