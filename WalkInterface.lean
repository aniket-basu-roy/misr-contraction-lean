module
public import Lax610153.Versions
public import Mathlib.Data.Fintype.EquivFin
public import RowLayout
@[expose] public section

/-!
Physical words and Lax610153 availability.

The two encodings agree definitionally on points and Boolean switches.
A word starts by leaving the opposite of its entry port. Consequently
an outgoing Lax tick x corresponds to entry (other x).
-/
namespace MISR.Integration

open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks
open Lax610153.Availability
open MISR.Walk MISR.Walk.Overlay

variable {m : ℕ}

example : Tick = Copy (Set Cell) ℝ := rfl
theorem switch_same (x : Tick) : flip x = other x := rfl
theorem twice (x : Tick) : other (other x) = x := by simp [other]

noncomputable def lookup (R : Lax610153.Walks.System) (x : Tick) : Option Tick :=
  open scoped Classical in
  if h : ∃ y, R x y then some h.choose else none

theorem lookup_iff {R : Lax610153.Walks.System} (h : Lax610153.Copies.PartialMatching R)
    (x y : Tick) : lookup R x = some y ↔ R x y := by
  unfold lookup
  split
  · rename_i ex
    rw [Option.some.injEq]
    exact ⟨fun e => e ▸ ex.choose_spec, fun r => h.1 _ _ _ ex.choose_spec r⟩
  · rename_i empty
    exact ⟨fun e => by contradiction,fun r => False.elim (empty ⟨y,r⟩)⟩

/-- Read a family of physical words at an outgoing tick. Only words whose
edges belong to the indicated version are included. -/
def readAt (mate : Tick → Option Tick) (U : Systems m) (A : Offers Tick) :
    ListOfWalks m := fun v x n =>
  ∃ w, A v.val w ∧ w.length = n ∧ Follows (matchOf mate) (other x) w ∧
    ∀ e ∈ w, U v e.1 e.2

private theorem enumerate (W : Finset (Fin m)) :
    ∃ V : MISR.Walk.Versions m, V.size = W.card ∧
      ∀ i, i < V.size → ∃ j ∈ W, V.atIdx i = j.val := by
  let f := W.equivFin.symm
  let g (i : ℕ) := if h : i < W.card then (f ⟨i,h⟩).val.val else 0
  have spec (i : ℕ) (h : i < W.card) : g i = (f ⟨i,h⟩).val.val := dif_pos h
  have inj : Distinct W.card g := by
    intro i j hi hj e
    rw [spec i hi, spec j hj] at e
    exact congrArg Fin.val (f.injective (Subtype.ext (Fin.ext e)))
  have valid : ∀ i, i < W.card → g i < m := by
    intro i hi
    rw [spec i hi]
    exact (f ⟨i,hi⟩).val.isLt
  exact ⟨⟨W.card,g,inj,valid⟩,rfl,fun i h =>
    ⟨(f ⟨i,h⟩).val,(f ⟨i,h⟩).property,spec i h⟩⟩

theorem word_determined {M : Matching Tick} {x : Tick} {u w : Word Tick}
    (hu : Follows M x u) (hw : Follows M x w) (len : u.length = w.length) :
    u = w := by
  obtain ⟨tail,e⟩ := common_prefix hu hw len.le
  rw [e,List.length_append] at len
  have nil := List.eq_nil_of_length_eq_zero (show tail.length = 0 by omega)
  simpa [nil] using e.symm

/-- The finite-set-indexed Lax invariant at base two. -/
theorem binary_availability {A : Offers Tick} (h : Invariant m A)
    (mate : Tick → Option Tick) (U : Systems m) :
    Lax610153.Availability.invariant 2 (readAt mate U A) := by
  intro x n W ne all
  obtain ⟨v,hv⟩ := ne
  obtain ⟨w,_,len,path,_⟩ := all v hv
  obtain ⟨V,sz,ranges⟩ := enumerate W
  have shared : Shared A V w := by
    intro i hi
    obtain ⟨j,hj,idx⟩ := ranges i hi
    obtain ⟨u,offer,lu,fu,_⟩ := all j hj
    rw [idx,← word_determined fu path (lu.trans len.symm)]
    exact offer
  have pos : 0 < V.size := by rw [sz]; exact Finset.card_pos.mpr ⟨v,hv⟩
  have cap := h V w pos shared
  rw [sz,len] at cap
  exact cap

theorem read_real {A : Offers Tick} {mate : Tick → Option Tick} {U : Systems m}
    {v : Fin m} {x : Tick} {n : ℕ} (off : readAt mate U A v x n) :
    ∃ y, journey (U v) n x y := by
  obtain ⟨w,offer,rfl,path,edges⟩ := off
  clear offer
  induction w generalizing x with
  | nil => exact ⟨x,rfl⟩
  | cons e w ih =>
    have eq : e.1 = other (other x) := path.1
    rw [twice] at eq
    have step := edges e List.mem_cons_self
    rw [eq] at step
    have next : Follows (matchOf mate) (other (other e.2)) w := by
      rw [twice]
      exact path.2.2
    obtain ⟨y,hy⟩ := ih next (fun f hf => edges f (List.mem_cons_of_mem _ hf))
    exact ⟨y,other e.2,by rw [twice]; exact step,hy⟩

/-- Reuse the existing panel geometry, replacing its version systems and
walk table. Every link in the new systems must be offered as a singleton.
The result retains the sharper cap although the upstream record itself
only requests the older bound. -/
theorem rebook {B : Cell} {src : Lax610153.Predecessor.Source B} {s : ℕ}
    (r : Lax610153.Versions.Record src m s) (hs : 0 < s)
    (U : Systems m) (A : Offers Tick) (inv : Invariant m A)
    (pair : ∀ v, Paired (U v)) (sub : ∀ v x y, U v x y → r.P x y)
    (single : ∀ v x y, U v x y → A v.val [(x,y)]) :
    ∃ out : Lax610153.Versions.Record src m s,
      out.R = r.R ∧ out.D = r.D ∧ out.P = r.P ∧ out.U = U ∧
      out.X = readAt (lookup r.P) U A ∧
      Lax610153.Availability.invariant 2 out.X := by
  have cap := binary_availability inv (lookup r.P) U
  have weak : 2 ≤ Lax610153.Versions.base s :=
    (by decide : 2 ≤ 20).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hs))
  have one (v : Fin m) (x y : Tick) (h : U v x y) :
      readAt (lookup r.P) U A v x 1 := by
    refine ⟨[(x,y)],single v x y h,rfl,?_,?_⟩
    · change x = other (other x) ∧ lookup r.P (other (other x)) = some y ∧ True
      rw [twice]
      exact ⟨rfl,(lookup_iff r.pairs.matching x y).mpr (sub v x y h),trivial⟩
    · intro e he
      obtain rfl := List.mem_singleton.mp he
      exact h
  let out : Lax610153.Versions.Record src m s :=
    {r with
      U := U
      X := readAt (lookup r.P) U A
      version := pair
      sub := sub
      real := fun _ _ _ => read_real
      single := one
      bound := fun a n W ne all =>
        (cap a n W ne all).trans_le (Nat.pow_le_pow_left weak _)}
  exact ⟨out,rfl,rfl,rfl,rfl,rfl,cap⟩

end MISR.Integration
