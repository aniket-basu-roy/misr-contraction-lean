module
public import ResLayer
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
    (div : Division M.rings (change G J r.R u.R) D)
    (Z : Split (change G J r.R u.R) D)
    (ready : Ready r M z) (read : Reads L i M)

variable (rows : Atlas (m k) i M)
    (fit : Fits rows div Z) (installed : Installed rows (L i))
    (packed : Complete u (Z.next M) W Y)

def FullSlot {C : Cycle (s k)} (c : Chart (m k) i C) (Y : Space d next) :=
  ∃ j, (Y.rows j).cyclic = true ∧ (∃ t, (Y.rows j).dom t) ∧
    (Y.rows j).d + 1 = C.len ∧ (∀ x : Tick, Y.touches j x ↔ occupies C C.base x) ∧
    Y.cyclicWords j = c.full

theorem FullSlot.available {C : Cycle (s k)} {c : Chart (m k) i C}
    (page : FullSlot c Y) : c.Available Y := by
  obtain ⟨j,cyc,_,_,touch,eq⟩ := page
  intro w ok
  refine .inr (.inr ⟨j,cyc,.inl (by rw [eq]; exact ok),?_⟩)
  intro e he
  have edge := ok.1.2 e he
  exact ⟨(touch _).mpr (edge_position edge),(touch _).mpr (edge_position (Or.symm edge))⟩

include ready packed in
theorem storage (p : Slice (s k)) (hp : p ∈ D) (live : saved (change G J r.R u.R) p) :
    FullSlot ((rows _ (div.parent _ hp)).panel h (div.whole _ hp) live)
      (reload h div rows Y) := by
  let C := transport p.1 p.2 (change G J r.R u.R)
  obtain ⟨j,cyc,dom,len,touch,_⟩ := packed.cyclic C ⟨p,⟨hp,live⟩,rfl⟩
  refine ⟨j,cyc,dom,len,touch,?_⟩
  funext w
  apply propext
  refine ⟨?_,fun ok => ⟨p,hp,live,touch,ok⟩⟩
  rintro ⟨q,hq,b,g,ok⟩
  obtain ⟨x,hx⟩ := live.1.band.nonempty
  have hit : occupies C C.base (C.row 0 x) := ⟨x,hx,0,live.1.positive,rfl⟩
  obtain ⟨a,ha,ax⟩ := transport_position live.2 hit
  obtain ⟨a',ha',ax'⟩ := transport_position b.2 ((g _).mp ((touch _).mpr hit))
  have same := h.transfer.2 _ _ _ ax ax'
  subst a'
  have key := slice_unique ready div hp hq ha ha' rfl
  subst q
  exact ok

include ready packed in
theorem nextAtlas :
    ∃ atlas : Atlas (m k) i (Z.next M), Installed atlas (reload h div rows Y) ∧
      (∀ C hc, FullSlot (atlas C hc) (reload h div rows Y)) := by
  have ex : ∀ C ∈ (Z.next M).rings, ∃ c : Chart (m k) i C, FullSlot c (reload h div rows Y) := by
    rintro _ ⟨p,⟨hp,live⟩,rfl⟩
    exact ⟨_,storage h div Z ready rows packed p hp live⟩
  choose atlas slot using ex
  exact ⟨atlas,fun C hc => (slot C hc).available,slot⟩

include ready packed in
theorem pairs_fwd (x y : Tick) (a : allPairs (Z.next M) x y) :
    (reload h div rows Y).offer [(x,y)] := by
  rcases a with path|⟨_,⟨p,⟨hp,live⟩,rfl⟩,arc⟩
  · exact (reload h div rows Y).read_offer True.intro (fun _ hf => by
      rw [List.mem_singleton.mp hf]; exact (packed.path x y).mp path)
  · have page := storage h div Z ready rows packed p hp live
    exact page.available _ (Chart.full_one _ arc)

end MISR.Integration.Destination.Native.Reseal
