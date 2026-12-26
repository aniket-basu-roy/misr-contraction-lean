module
public import StaggerSystem
public import StaggerPath
public import StaggerLoop
public import PathRead

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B) [Std.IsLinearOrder X]
open Marked Opened Lean.Grind
variable [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]

/-- Only the data that generated this very batch can be used for phases. -/
inductive Display (B : Plan J X m L) (a : Label J m N) where
  | plain (h : ¬ (B.pending a.1).Internal a.2)
  | moving {j : Fin m} (A : Charts (B.pending a.1) a.2 j) (c : Complete X)
      (ts : List {t // (B.pending a.1).cell a.2 t}) (res : Fin m)
      (eq : B.batch a = A.batch c ts res)

abbrev Displays (B : Plan J X m L) := ∀ a : Label J m N, Display B a

noncomputable def phase {a : Label J m N} : Display B a → Offers (Copy P X)
  | .plain _ => fun _ _ => False
  | .moving A c ts res hA => (R.system a A c ts res hA).offers

variable (U : Displays B)

theorem phase_reverse {a : Label J m N} {i : Nat} {w : Word (Copy P X)}
    (h : R.phase (U a) i w) : R.phase (U a) i (back w) := by
  cases u : U a with
  | plain _ => rw [u] at h; exact False.elim h
  | moving A c ts res eq =>
    rw [u] at h
    exact (R.system a A c ts res eq).offers_back h

theorem phase_factor {a : Label J m N} (k : Fin m) (x y z : Word (Copy P X))
    (h : R.phase (U a) k.val (x ++ (y ++ z))) : R.phase (U a) k.val y := by
  cases u : U a with
  | plain _ => rw [u] at h; exact False.elim h
  | moving A c ts res eq =>
    rw [u] at h
    exact (R.system a A c ts res eq).offers_factors _ k.isLt x y z h

/-- Domination is only needed at this word. Other atoms can have
their own grids, orientations, or no moving blocks at all. -/
theorem phase_block {a : Label J m N} {w : Word (Copy P X)}
    (k : Fin m) (h : R.phase (U a) k.val w) (multi : 2 ≤ hits R.flag w)
    (T : Offers (Copy P X)) (all : ∀ i, i < m → T i w → R.phase (U a) i w) :
    BlockData m (oldOffers L) T R.flag w := by
  cases u : U a with
  | plain _ => rw [u] at h; exact False.elim h
  | moving A c ts res eq =>
    rw [u] at h all
    let S := R.system a A c ts res eq
    obtain ⟨base,V,b,pos,gap,old,between,loc,cut⟩ :=
      S.block S.covers_self k.isLt (w:=w) h multi
    exact ⟨base,V,b,pos,gap,old,fun i hi p => between i hi (all i hi p),loc,
      fun j hj p => cut j hj (all _ (V.valid j hj) p)⟩

end MISR.Walk.Overlay.Plan.Round

