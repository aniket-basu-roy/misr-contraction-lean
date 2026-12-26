module
public import IterateStep
public import RenderStart
@[expose] public section

/-! Start from the transferred stage. Each live cyclic list initially
consists of a single retained center with no clipped ends. -/
namespace MISR.Integration.Iteration
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Bands
open Lax610153.Extensions Lax610153.Levels Lax610153.Predecessor Lax610153.CyclicStrip
open Lax610153.Required Lax610153.TimeRanges Lax610153.Walks Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Integration.Global
open Destination Destination.Native.Render
open scoped Classical
variable {ι : Type} {B : Cell} {S : ι → Segment} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {g : Rules ι} {D : FrameData h}
    {A : Landing D t e} (p : A.Prepared) (adv : Advance g MateRound.neutralPolicy h e t)
    (I : A.Images)

noncomputable def initial : State t.book A.FreshId where
  n := (starting I).N
  L := A.Y
  mate := (starting I).mate
  J := Lax610153.Intervals.added A.G A.H A.K
  F := p.family (A.marks adv)
  X := p.sample adv
  signs := A.signs
  prior := A.prior_sub
  cover := fun v => (A.out v).cover
  sound := (starting I).sound
  first := fun v j _ => p.first v j
  full := A.P.full
  fresh := A.fresh_sub
  pl := p.legs
  lim := A.live_cap
  hist := A.hist

noncomputable def stock : (initial p adv I).Stock := fun v j =>
  let a := chosenPage I v j
  { C := a.C
    length := a.length
    inside := fun x => (a.touch x).mpr
    chart := fun _ => a.c
    available := fun _ => a.available
    P := fun _ _ => False
    touch := fun _ _ h => h.elim
    apart := fun _ _ h => h.elim
    reverse := fun _ _ h => h.elim
    cost := ⟨∅,Set.finite_empty,by simp,by simp,by ext; simp [Lax610153.BandMaps.dom],by simp⟩
    lift := by
      intro w _ no
      cases w with
      | nil => exact .inl rfl
      | cons e w => exact (no e List.mem_cons_self).elim }

theorem oldStock (v : Fin (m k)) (e : Tick × Tick)
    (kept : (starting I).kept v e) :
    Kept ((initial p adv I).L v.val) (stock p adv I v) e := by
  rcases kept with path | ⟨j,guard,ok⟩
  · exact .inl path
  have live : (((starting I).display v).ring j).base.Nonempty := by
    obtain ⟨_,⟨x,hx,_⟩,_⟩ := guard
    exact ⟨_,hx⟩
  exact .inr ⟨j,.inr ⟨live,guard,ok⟩⟩

end MISR.Integration.Iteration
