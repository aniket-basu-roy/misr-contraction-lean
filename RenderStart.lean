module
public import RenderWork
@[expose] public section

/-! Render the actual transferred layer, retaining the supplied atlas
on every already-charted slot. Unused slots are filled from the physical
transfer witnesses, including one-row cyclic slots with no edges. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Bands
open Lax610153.Levels Lax610153.Predecessor Lax610153.CyclicStrip
open Lax610153.TimeRanges Lax610153.Walks Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay
open MISR.Integration.Global
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {D : FrameData h} {A : Landing D t e}
    {n : ℕ} {mate : Tick → Option Tick} {L : Space n mate} {x y : Tick}

theorem path_of_read (r : L.Primitive x y ∧ L.pathOnly x.1) : path L x y := by
  obtain ⟨⟨j,u,d,edge⟩,p⟩ := r
  refine ⟨j,?_,u,d,edge⟩
  obtain ⟨l,hl,⟨rfl,_⟩|⟨rfl,_⟩⟩ := edge
  · exact p j l u ⟨hl.le,d,rfl⟩
  · exact p j (l+1) u ⟨hl,d,rfl⟩

variable (I : A.Images) (v : Fin (m k))

structure Page (I : A.Images) (v : Fin (m k)) (j : Loop (A.Y v.val)) where
  C : Cycle (s k)
  c : Reseal.Chart (m k) v.val C
  available : c.Available (A.Y v.val)
  length : ((A.Y v.val).rows j.val).d+1 = C.len
  touch : ∀ x, (A.Y v.val).touches j.val x ↔ occupies C C.base x
  old : ∀ X, ∀ hx : X ∈ (I.M v).rings,
    (∀ x, (A.Y v.val).touches j.val x ↔ occupies X X.base x) →
    ∀ e : Tick × Tick, guard X e.1 e.2 →
    ((I.atlas v X hx).flag e = false ∨ (I.atlas v X hx).retain e) →
    guard C e.1 e.2 ∧ (c.flag e = false ∨ c.retain e)

theorem page (j : Loop (A.Y v.val)) : Nonempty (Page I v j) := by
  let fits (C : Cycle (s k)) := ∀ x, (A.Y v.val).touches j.val x ↔ occupies C C.base x
  by_cases found : ∃ C ∈ (I.M v).rings, fits C
  · obtain ⟨C,hC,hit⟩ := found
    obtain ⟨l,_,_,size,touch,_⟩ := I.full v C hC
    obtain ⟨u,d⟩ := j.property.1
    let x := ((A.Y v.val).rows j.val).entry u 0
    have atZero : (A.Y v.val).rowAt j.val 0 u x.1 := ⟨Nat.zero_le _,d,rfl⟩
    have occ := (hit x).mp ⟨_,_,atZero⟩
    obtain ⟨_,_,r⟩ := (touch x).mpr occ
    have same := ((A.Y v.val).row_unique atZero r).1
    subst l
    refine ⟨⟨C,I.atlas v C hC,(I.full v C hC).available,size,hit,?_⟩⟩
    intro X hx matchAt
    have eq := (I.ready v).cycles.apart _ hC _ hx x occ ((matchAt _).mp ⟨_,_,atZero⟩)
    subst X
    exact fun _ g safe => ⟨g,safe⟩
  · obtain ⟨C,c,slot,_,len,hit,_⟩ := A.live_chart v j.val j.property.2 j.property.1
    exact ⟨⟨C,c,slot.available,len,hit,fun X hx proofMatch => (found ⟨X,hx,proofMatch⟩).elim⟩⟩

noncomputable def chosenPage (j : Loop (A.Y v.val)) := Classical.choice (page I v j)

noncomputable def starting : Stage t where
  N := capacity k D.size t.A.M.ncard
  mate := priorMate h.book (change A.G A.J h.book.R t.book.R)
  L := A.Y
  cap := A.live_cap
  history := A.hist
  common := by
    intro x y edge
    have pair := moved_matching A.pr.bounded.transfer h.book.pairs
    rw [A.pr.common]
    exact .inl ((lookup_iff pair.matching x y).mp edge)
  own := fun v => (A.out v).unique
  sound := by
    intro v x y ok
    rcases (I.exactPairs v _ _).mp ok with path|⟨C,hc,edge⟩
    · exact (I.ready v).sub _ _ path
    · exact (I.ready v).cycles.sub C hc _ _ edge
  display := fun v => ⟨fun j => (chosenPage I v j).C,fun j => (chosenPage I v j).c,
    fun j => (chosenPage I v j).available,fun j => (chosenPage I v j).length,
    fun j => (chosenPage I v j).touch⟩

theorem starting_preserves (f : Tick × Tick) (old : Safe (I.atlas v) f) :
    (starting I).kept v f := by
  rcases old with path | ⟨C,hc,g,ok⟩
  · exact .inl (path_of_read ((I.read v).paths _ _ path))
  obtain ⟨j,cyc,d,_,touch,_⟩ := I.full v C hc
  let a : Loop (A.Y v.val) := ⟨j,d,cyc⟩
  exact .inr ⟨a,(chosenPage I v a).old _ hc touch f g ok⟩

end MISR.Integration.Destination.Native.Render
