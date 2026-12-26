module
public import ResStore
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

include packed in
theorem pairs_rev (x y : Tick) (a : (reload h div rows Y).offer [(x,y)]) :
    allPairs (Z.next M) x y := by
  rcases a with nil|path|⟨j,_,tab,_⟩
  · contradiction
  · obtain ⟨_,es⟩ := Y.path_read path
    have seen := es (x,y) (List.mem_singleton_self _)
    exact .inl ((packed.path x y).mpr ⟨seen.1,seen.2.1⟩)
  · rcases tab with ⟨p,hp,live,_,ok⟩|⟨p,hp,live,_,ok⟩
    · exact .inr ⟨_,⟨p,⟨hp,live⟩,rfl⟩,ok.1.2 _ (List.mem_singleton_self _)⟩
    · have rev := ok.1.2 (y,x) (by simp [back])
      exact .inr ⟨_,⟨p,⟨hp,live⟩,rfl⟩,Or.symm rev⟩

theorem protected_sub {x y : Tick} (p : protectedPairs M x y) : allPairs M x y := by
  rcases p with e|⟨C,hc,_,_,e⟩
  · exact .inl e
  · exact .inr ⟨_,hc,edges_weaken (fun _ t => t.1) e⟩

include packed ready in
theorem pairs (x y : Tick) :
    (reload h div rows Y).offer [(x,y)] ↔ allPairs (Z.next M) x y :=
  ⟨pairs_rev h div Z rows packed x y,pairs_fwd h div Z ready rows packed x y⟩

end MISR.Integration.Destination.Native.Reseal
