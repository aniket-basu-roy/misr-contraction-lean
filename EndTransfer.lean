module
public import NativeBridge
public import EndInstall
@[expose] public section

namespace MISR.Integration
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks
open Lax610153.Versions (Record Progress)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {B : Cell} {src dst : Lax610153.Predecessor.Source B}
    {N : Lax610153.Subdivision.Layout B} {G : Lax610153.Children.Family src N}
    {H : Lax610153.Transfer.Entry → Set ℝ}
    {J F : Lax610153.Transfer.Entry × Lax610153.Transfer.Entry → Set ℝ}
    {M t n : ℕ} {ι : Type} [DecidableEq ι] {q r : Lax610153.Combs.State ι}
    {a : Record src M t} {b : Record dst M t}

/-- The upstream geometric transition supplies the matching needed by
the end-path assembler, even in the presence of additional fresh links. -/
theorem progress_carries (p : Progress q r G H J F a b) :
    EndFiber.CarriedMate (fromChange p.bounded) (lookup a.P) (lookup b.P) := by
  intro u v y z link l r
  apply (lookup_iff b.pairs.matching y z).mpr
  rw [p.common]
  exact Or.inl ⟨u,v,(change_iff p.bounded _ _).mp l,(change_iff p.bounded _ _).mp r,
    (lookup_iff a.pairs.matching _ _).mp link⟩

/-- Every requested set of broken end pieces can be rebuilt using the
actual new upstream matching. There is no hypothesis on the output layer. -/
theorem install_ends (p : Progress q r G H J F a b)
    {L : ℕ → Layer ℝ (Set Cell) ℝ n (lookup a.P)}
    (D : Catalog M L) (E : D.EventsAt) (maps : D.HasMaps) (matched : D.Matched)
    (built : Staggered (Set Cell) ℝ M (oldOffers L))
    (jobs : ∀ v, List (D.Request (fromChange p.bounded) E v))
    (distinct : ∀ v, ((jobs v).map Catalog.Request.key).Nodup) :
    ∃ z, ∃ out : ℕ → Layer ℝ (Set Cell) ℝ z (lookup b.P),
      (∀ v : Fin M, Catalog.EndOutput (jobs v) (out v.val)) ∧
      D.Packed (fromChange p.bounded) E out ∧
      LocalLift M (fromChange p.bounded).send (oldOffers L) (oldOffers out) ∧
      primitiveRows M out ≤ 2^(M-1) * Plan.Round.total M out ∧
      Lax610153.Availability.invariant 2
        (readAt (lookup b.P) (keptPairs b.P M out) (oldOffers out)) := by
  obtain ⟨z,out,h,pack,lift⟩ := Catalog.assemble_ends maps matched (progress_carries p) jobs distinct
  have hist := D.packed_staggered _ E out pack built
  have none : ∀ v : Fin M, Live (out v.val) → False := by
    rintro v ⟨j,cyc,live⟩
    exact Bool.false_ne_true (((h v).path j live).symm.trans cyc)
  exact ⟨z,out,h,pack,lift,rows_cap (noCycles none) hist,
    binary_availability hist.invariant _ _⟩

end MISR.Integration
