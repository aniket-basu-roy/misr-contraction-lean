module
public import GlobalSafety
@[expose] public section

/-! Reconstruct the transferred atlas and classify actual events before contraction. -/
namespace MISR.Integration.Global
open Lax610153.Groups Lax610153.Spines Lax610153.Combs Lax610153.Bands
open Lax610153.Extensions Lax610153.Versions Lax610153.Levels Lax610153.Predecessor
open Lax610153.Required Lax610153.TimeRanges Lax610153.Walks Lax610153.CyclicStrip
open Lax610153.Refinement Lax610153.Subdivision Lax610153.Transfer Lax610153.Update
open Lax610153.Intervals (added)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Destination Destination.Native Destination.Native.Reseal Lax610153Proofs
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {k e : ℕ}
    {h t : Level S B (m k) (s k)} {g : Rules ι}

open Lax610153.StripFamily (Ready onRing)
open Lax610153.Deletions (eligible)
variable {D : FrameData h}
namespace Landing
variable (A : Landing D t e)

theorem before (v : Fin (m k)) :
    ∃ M : Destination.Family (s k), ∃ W : Paths, ∃ a : Atlas (m k) v.val M,
      Ready t.book M (2 * layerRows M W) ∧
      Lax610153.Strips.Tiling {x ∈ states t.book | ¬onRing M.rings x} M.path W ∧
      Reads A.Y v.val M ∧ layerRows M W ≤ Destination.allowance k D.size t.A.M.ncard ∧
      (∀ C ∈ M.rings, C.len ≤ 2^(m k)) ∧
      (∀ C hc, FullSlot (a C hc) (A.Y v.val)) ∧
      (∀ x y, (A.Y v.val).offer [(x,y)] ↔ allPairs M x y) ∧
      ∀ x y, D.safe v x → Sent (fromChange A.pr.bounded).send x y → Safe a y := by
  obtain ⟨d,Z,div,why,fit,_,pairs,path,W,til,price,rd,cap,slots,_⟩ := (A.out v).source
  have ready := readyOfTiling (D.rings v) (D.source.paired v) (D.source.sub v)
    (D.away v) (D.tiling v)
  obtain ⟨a,full,save⟩ := atlas_safe A.pr.bounded div Z ready _ slots fit why
  refine ⟨Z.next (D.M v),W,a,rd,til,⟨fun x y => (path _ _).mp,?_⟩,price,cap,full,pairs,save⟩
  intro C hc
  obtain ⟨j,_,⟨x,hx⟩,len,_⟩ := full C hc
  exact ⟨j,x,hx,len.symm⟩

/-- This is a concrete intermediate representation for one contraction stage. -/
structure Images (A : Landing D t e) where
  M : Fin (m k) → Destination.Family (s k)
  W : Fin (m k) → Paths
  atlas : Charts M
  ready : ∀ v, Ready t.book (M v) (2 * layerRows (M v) (W v))
  tiling : Lax610153.RowAccounting.rendered t.book M W
  read : ∀ v, Reads A.Y v.val (M v)
  price : ∀ v, layerRows (M v) (W v) ≤ Destination.allowance k D.size t.A.M.ncard
  cap : ∀ v, ∀ C ∈ (M v).rings, C.len ≤ 2^(m k)
  full : ∀ v C hc, FullSlot (atlas v C hc) (A.Y v.val)
  exactPairs : ∀ v : Fin (m k), ∀ x y, (A.Y v.val).offer [(x,y)] ↔ allPairs (M v) x y
  save : ∀ v x y, D.safe v x → Sent (fromChange A.pr.bounded).send x y → Safe (atlas v) y

theorem images : Nonempty A.Images := by
  choose M W a ready til read price cap full pairs save using A.before
  exact ⟨M,W,a,ready,til,read,price,cap,full,pairs,save⟩

theorem born (adv : Advance g MateRound.neutralPolicy h e t)
    {i : ι} (hi : i ∈ h.q.free \ t.q.free)
    (ok : S i ∉ Rod.bar '' discarded t.A) :
    ∃ (j : Rod) (f : Tick × Tick), j.bar = S i ∧ j ∈ eligible h.A t.A ∧
      ActualEdge t.A t.book.R j f ∧
      ∃ a x, (A.P.pending a).pair.dom x ∧ (A.P.pending a).pair.tip false x = f.1 ∧
        (A.P.pending a).pair.tip true x = f.2 := by
  obtain ⟨old,gone⟩ := Finset.mem_sdiff.mp hi
  have mem : S i ∈ Rod.bar '' (t.A.D \ t.A.M) :=
    adv.teeth.symm ▸ Or.inr (Set.mem_image_of_mem _ ⟨old,gone⟩)
  obtain ⟨j,hj,bar⟩ := mem
  have fresh : j ∉ h.A.D := by
    intro before
    have away := (h.recorded.reserved j before i old).1
    rw [bar] at away
    have ne : (heights (S i)).Nonempty := by
      unfold heights
      split <;> simp
    obtain ⟨p,hp⟩ := ne
    exact Set.disjoint_left.mp away hp hp
  have elig : j ∈ eligible h.A t.A := ⟨hj,fresh,fun bad => ok ⟨j,bad,bar⟩⟩
  obtain ⟨f,actual,rel,_⟩ :=
    actual_birth A.pr h.recorded adv.keeps adv.marks adv.teeth A.step elig
  exact ⟨j,f,bar,elig,actual,(A.P.graph _ _).mp rel⟩

end Landing
end MISR.Integration.Global
