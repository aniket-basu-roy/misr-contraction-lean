module
public import PhaseFit
@[expose] public section

/-! Lifting through a subdivision satisfying the native phase policy. -/
namespace MISR.Integration.Destination.Native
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
    (fit : PhaseFitted rows div Z)
    (ready : Ready r M z) (read : Reads L i M)

include fit ready read in
theorem phasePathLift {w : Word Tick} (hw : Through (change G J r.R u.R) (Z.rel M) w) :
    ∃ t, Carries (fromChange h).send t w ∧ (L i).offer t := by
  obtain ⟨v,c,sw,all⟩ := hw.invert h
  rcases oneOrigin ready div sw (fun f hf => Z.sub M (all f hf)) with old|⟨p,hp,g⟩
  · exact ⟨v,c,readsOffers read _ sw old⟩
  let a := rows p.1 (div.parent _ hp.1)
  have each : ∀ f ∈ v, kept p (Z.cell p) f.1 f.2 :=
    fun f hf => localEdges div Z ready hp (g f hf) (all f hf)
  rcases (fit p hp).lift with gap|free
  · exact (a.brokenLift h (W:=p.2) gap ⟨hw.1,carriedEdges h c g⟩).2
  · exact ⟨v,c,free _ sw each⟩

include fit ready read in
theorem phaseScreenLift {w : Word Tick} (hw : screen h rows div Z w) :
    ∃ t, Carries (fromChange h).send t w ∧ (L i).offer t := by
  rcases hw with path|⟨p,hp,g,test⟩
  · exact phasePathLift h rows div Z fit ready read path
  · let a := rows p.1 (div.parent _ hp)
    exact a.permittedLift _ test (a.walk h (W:=p.2) g)

variable (packed : Complete u (Z.next M) W Y)
include fit ready read packed in
theorem phaseSealedLift {w : Word Tick} (hw : (sealLayer h rows div Z Y).offer w) :
    ∃ t, Carries (fromChange h).send t w ∧ (L i).offer t := by
  rcases hw with nil|path|⟨_,_,tab,_⟩
  · subst w; exact ⟨[],True.intro,.inl rfl⟩
  · obtain ⟨sw,es⟩ := Y.path_read path
    exact phasePathLift h rows div Z fit ready read ⟨sw,fun f hf =>
      (packed.path _ _).mpr ⟨(es f hf).1,(es f hf).2.1⟩⟩
  · rcases tab with ⟨_,ok⟩|⟨_,ok⟩
    · exact phaseScreenLift h rows div Z fit ready read ok
    · obtain ⟨v,c,off⟩ := phaseScreenLift h rows div Z fit ready read ok
      exact ⟨back v,by simpa only [back_back] using carry_reverse c,(L i).reverse off⟩

end MISR.Integration.Destination.Native
