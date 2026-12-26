module
public import ResTransfer
@[expose] public section
namespace MISR.Integration.Destination.Native.Reseal
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record Progress)
open Lax610153.StripFamily (onRing Ready protectedPairs)
open Lax610153.RowAccounting (rendered totalRows)
open Lax610153.Refinement Lax610153.Subdivision Lax610153.Transfer
open Lax610153.CycleDivision Lax610153.Spines Lax610153.Combs Lax610153.Update
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {B : Cell} {A T : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
    {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ}
    {k n q b : ℕ} {r : Record A (m k) (s k)} {u : Record T (m k) (s k)}
    {mate : Tick → Option Tick} {L : ℕ → Space n mate}
    {ι : Type} {S : ι → Segment} {w t : State ι} {d : ℕ}

open Lax610153.Intervals (Arc ValidArc added)
variable {M : Fin (m k) → Family (s k)} {V : Fin (m k) → Paths}
    {rows : Charts M}
    {Y : ℕ → Space (capacity k q b) (priorMate r (change G J r.R u.R))}

variable {bd : Bounded G H J K r.R u.R}

/-- A destination carries its exact lineage in addition to its storage slot. -/
def Successor (bd : Bounded G H J K r.R u.R) {M : Family (s k)} {i : ℕ}
    (old : Atlas (m k) i M) {C : Cycle (s k)} (c : Chart (m k) i C) :=
  ∃ p : Slice (s k), ∃ hc : p.1 ∈ M.rings,
    ∃ whole : wholePart p.1 p.2, ∃ live : saved (change G J r.R u.R) p,
      (⟨C,c⟩ : Σ C, Chart (m k) i C) =
      ⟨_,(old _ hc).panel bd whole live⟩

theorem Realized.again {v : Fin (m k)}
    (o : Realized bd v L (M v) (rows v) q b (Y v.val)) :
    ∃ E : Family (s k), ∃ W : Paths, ∃ a : Atlas (m k) v.val E,
      Ready u E (2 * layerRows E W) ∧
      Lax610153.Strips.Tiling {x ∈ states u | ¬onRing E.rings x} E.path W ∧
      Reads Y v.val E ∧ layerRows E W ≤ allowance k q b ∧
      (∀ C ∈ E.rings, C.len ≤ 2^(m k)) ∧ Installed a (Y v.val) ∧
      (∀ C hc, FullSlot (a C hc) (Y v.val) ∧ Successor bd (rows v) (a C hc)) ∧
      (∀ x y, (Y v.val).offer [(x,y)] ↔ allPairs E x y) := by
  obtain ⟨D,Z,div,_,_,_,pairs,path,W,til,price,ready,cap,slots,_⟩ := o.source
  let E := Z.next (M v)
  have ex : ∀ C ∈ E.rings, ∃ c : Chart (m k) v.val C,
      FullSlot c (Y v.val) ∧ Successor bd (rows v) c := by
    rintro _ ⟨p,⟨hp,live⟩,rfl⟩
    exact ⟨_,slots _ hp live,p,div.parent p hp,div.whole p hp,live,rfl⟩
  choose a good using ex
  refine ⟨E,W,a,ready,til,⟨fun x y => (path _ _).mp,?_⟩,price,cap,
    fun C hc => (good C hc).1.available,good,pairs⟩
  intro C hc
  obtain ⟨j,_,⟨t,dom⟩,len,_⟩ := (good C hc).1
  exact ⟨j,t,dom,len.symm⟩

theorem next_input (hk : 0 < k)
    (out : ∀ v : Fin (m k), Realized bd v L (M v) (rows v) q b (Y v.val))
    (hist : Staggered (Set Cell) ℝ (m k) (oldOffers Y))
    (overhead : previousSize T + u.D.ncard ≤ 90000*(q+b)) :
    ∃ E W, ∃ a : Charts E, Input u E W Y (2^(30*m k)*(q+b)) ∧
      (∀ v, Installed (a v) (Y v.val)) ∧
      (∀ v C hc, FullSlot (a v C hc) (Y v.val) ∧ Successor bd (rows v) (a v C hc)) ∧
      (∀ v x y, (Y v.val).offer [(x,y)] ↔ allPairs (E v) x y) := by
  choose E W a ready til read price cap inst full pairs using
    fun v => Realized.again (M:=M) (rows:=rows) (Y:=Y) (out v)
  refine ⟨E,W,a,⟨fun v => (ready v).cycles,fun v => (ready v).paired,
    fun v => (ready v).sub,fun v => (ready v).away,til,read,cap,hist,?_⟩,inst,full,pairs⟩
  have sum : totalRows E W ≤ m k * allowance k q b := by
    have z := Finset.sum_le_sum (s:=Finset.univ)
      (fun (v : Fin (m k)) _ => price v)
    change (∑ v, layerRows (E v) (W v)) ≤ m k * allowance k q b
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using z
  exact transferAllowance (p₀:=0) hk (sum.trans (allowance_sum _ _ _)) overhead

end MISR.Integration.Destination.Native.Reseal
