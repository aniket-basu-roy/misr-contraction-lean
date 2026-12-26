module
public import ResFit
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

/-- Only the cyclic tables are replaced. Storage, row numbers and the
two matching maps are the ones produced by the original assembly. -/
noncomputable def reload (h : Bounded G H J K r.R u.R)
    (div : Division M.rings (change G J r.R u.R) D)
    (rows : Atlas (m k) i M) (Y : Space d next) : Space d next :=
  {Y with cyclicWords := fun j w =>
    ∃ p, ∃ hp : p ∈ D, ∃ live : saved (change G J r.R u.R) p,
      let C := transport p.1 p.2 (change G J r.R u.R)
      (∀ x, Y.touches j x ↔ occupies C C.base x) ∧
        ((rows _ (div.parent p hp)).panel h (div.whole p hp) live).full w}

include fit installed ready read in
theorem pathLift {w : Word Tick} (hw : Through (change G J r.R u.R) (Z.rel M) w) :
    ∃ t, Carries (fromChange h).send t w ∧ (L i).offer t := by
  obtain ⟨v,c,sw,all⟩ := hw.invert h
  rcases oneOrigin ready div sw (fun f hf => Z.sub M (all f hf)) with old|⟨p,hp,g⟩
  · exact ⟨v,c,readsOffers read _ sw old⟩
  have each : ∀ f ∈ v, kept p (Z.cell p) f.1 f.2 :=
    fun f hf => localEdges div Z ready hp (g f hf) (all f hf)
  refine ⟨v,c,installed p.1 (div.parent _ hp.1) v ⟨⟨sw,?_⟩,?_⟩⟩
  · exact fun e he => edges_weaken (fun _ h => h.1) (g e he)
  · rcases (fit p hp).2 with gap|free
    · exact Chart.gap h (rows _ (div.parent _ hp.1)) (div.whole _ hp.1) gap sw g c hw.1
    · exact free v sw each

include installed in
theorem cycleLift {w : Word Tick} {j : Fin d}
    (tab : (reload h div rows Y).cyclicWords j w) :
    ∃ t, Carries (fromChange h).send t w ∧ (L i).offer t := by
  obtain ⟨p,hp,live,_,ok⟩ := tab
  let chart := rows _ (div.parent _ hp)
  obtain ⟨v,g,old⟩ := (chart.panel_full h (div.whole _ hp) live ok.1).mp ok
  exact ⟨v,g,installed _ (div.parent _ hp) v old⟩

include fit installed ready read packed in
theorem layerLift {w : Word Tick} (hw : (reload h div rows Y).offer w) :
    ∃ t, Carries (fromChange h).send t w ∧ (L i).offer t := by
  rcases hw with nil|path|⟨j,_,tab,_⟩
  · subst w; exact ⟨[],True.intro,.inl rfl⟩
  · obtain ⟨sw,es⟩ := Y.path_read path
    exact pathLift h div Z ready read rows fit installed ⟨sw,fun f hf =>
      (packed.path _ _).mpr ⟨(es f hf).1,(es f hf).2.1⟩⟩
  · rcases tab with ok|ok
    · exact cycleLift h div rows installed (Y:=Y) (j:=j) ok
    · obtain ⟨v,c,off⟩ := cycleLift h div rows installed (Y:=Y) (j:=j) ok
      exact ⟨back v,by simpa only [back_back] using carry_reverse c,(L i).reverse off⟩

end MISR.Integration.Destination.Native.Reseal
