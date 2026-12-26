module
public import ResTable
@[expose] public section
namespace MISR.Integration.Destination.Native.Reseal
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (Ready protectedPairs)
open Lax610153.CycleDivision
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {B : Cell} {A T : Source B} {N : Lax610153.Subdivision.Layout B}
    {G : Lax610153.Children.Family A N}
    {H : Lax610153.Transfer.Entry → Set ℝ}
    {J K : Lax610153.Transfer.Entry × Lax610153.Transfer.Entry → Set ℝ}
    {n k i z d : ℕ} {mate next : Tick → Option Tick} {L : ℕ → Space n mate}
    {r : Record A (m k) (s k)} {u : Record T (m k) (s k)}
    {M : Family (s k)} {D : Set (Slice (s k))}
    {W : Paths} {Y : Space d next}
    (h : Bounded G H J K r.R u.R)
    (rows : Rows (m k) i (L i) M)
    (div : Division M.rings (change G J r.R u.R) D)
    (Z : Split (change G J r.R u.R) D)
    (fit : Fitted rows div Z)
    (ready : Ready r M z) (read : Reads L i M)


def Stored {C : Cycle (s k)} (c : Chart (m k) i C) (Y : Space d next) :=
  ∃ j, (Y.rows j).cyclic = true ∧ (∃ t, (Y.rows j).dom t) ∧
    (Y.rows j).d + 1 = C.len ∧ (∀ x : Tick, Y.touches j x ↔ occupies C C.base x) ∧
    Y.cyclicWords j = c.table

variable {p : Slice (s k)} (hp : p ∈ D) (live : saved (change G J r.R u.R) p)
    (mtd : MountedRows rows)
include ready hp live in
theorem first_table (j : Fin d)
    (tab : Y.cyclicWords j = allow (transport p.1 p.2 (change G J r.R u.R)))
    (mt : Mount (rows _ (div.parent p hp)).book) :
    let c := Chart.initial (rows _ (div.parent p hp)) mt
      (ready.cycles.regular _ (div.parent p hp))
    (sealLayer h rows div Z Y).cyclicWords j =
      (c.panel h (div.whole p hp) live).table := by
  intro c
  let C := transport p.1 p.2 (change G J r.R u.R)
  let a := rows _ (div.parent p hp)
  funext w
  apply propext
  change Y.cyclicWords j w ∧ screen h rows div Z w ↔ allow C w ∧ a.permitted (fromChange h) w
  rw [tab]
  have slice (g : allow C w) : RowChart.sliceWalk (change G J r.R u.R) p w := by
    refine ⟨g.1,?_⟩
    intro f hf
    obtain ⟨z,_,e⟩ := g.2 f hf
    have full := edges_weaken (fun _ hx => hx.1) e
    rw [edges_transport live.2 h.transfer] at full
    exact full
  refine ⟨fun ok => ⟨ok.1,?_⟩,fun ok => ⟨ok.1,.inr ⟨p,hp,slice ok.1,ok.2⟩⟩⟩
  cases w with
  | nil => exact .inl (Nat.zero_le _)
  | cons e w =>
    obtain ⟨x,y,xe,_,edge⟩ := (slice ok.1).2 e (by simp)
    have eq (q : Slice (s k)) (hq : q ∈ D)
        (f : moved (change G J r.R u.R) (piece q) e.1 e.2) : p = q := by
      obtain ⟨v,t,ve,_,g⟩ := f
      have same := h.transfer.2 _ _ _ xe ve
      subst v
      exact slice_unique ready div hp hq (edge_position edge) (edge_position g) rfl
    rcases ok.2 with path|⟨q,hq,walk,test⟩
    · obtain ⟨x',y',b,d,k'⟩ := path.2 e (by simp)
      rcases Z.sub M k' with old|⟨q,hq,src⟩
      · have same := h.transfer.2 _ _ _ xe b
        subst x'
        exact (slice_away ready div hp (edge_position edge) old rfl).elim
      · have key := eq q hq.1 ⟨_,_,b,d,src⟩
        subst q
        exact (hq.2 live).elim
    · have key := eq q hq (walk.2 e (by simp))
      subst q
      exact test

include ready hp live mtd in
theorem first_stored (packed : Complete u (Z.next M) W Y) :
    let a := rows _ (div.parent p hp)
    ∃ mt : Mount a.book,
      Stored ((Chart.initial a mt (ready.cycles.regular _ (div.parent p hp))).panel
        h (div.whole p hp) live) (sealLayer h rows div Z Y) := by
  intro a
  obtain ⟨mt⟩ := mtd _ (div.parent p hp)
  obtain ⟨j,cyc,dom,len,touch,tab⟩ :=
    packed.cyclic _ (show transport p.1 p.2 (change G J r.R u.R) ∈ (Z.next M).rings from
      ⟨p,⟨hp,live⟩,rfl⟩)
  exact ⟨mt,j,cyc,dom,len,touch,first_table h rows div Z ready hp live j tab mt⟩
end MISR.Integration.Destination.Native.Reseal
