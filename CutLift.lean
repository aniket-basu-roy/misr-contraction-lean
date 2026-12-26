module
public import CutPolicy
public import CutTiling
@[expose] public section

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
    (fit : Fitted rows div Z)
    (ready : Ready r M z) (read : Reads L i M)

/- Recover the refined edges at the *same* parent slice as the original word. -/
include ready div in
theorem localEdges {p : Slice (s k)} (hp : p ∈ openedSet (change G J r.R u.R) D)
    {x y : Tick} (e : piece p x y) (g : Z.rel M x y) : kept p (Z.cell p) x y := by
  rcases g with old|⟨q,hq,j,eq⟩
  · exact (slice_away ready div hp.1 (edge_position e) old rfl).elim
  · have otherEdge : piece q x y :=
      edges_weaken (fun _ h => ⟨h.1,Z.inside q hq j h.2⟩) eq
    have key := slice_unique ready div hp.1 hq.1 (edge_position e) (edge_position otherEdge) rfl
    subst q
    exact ⟨j,eq⟩

private theorem zeroHits {w : Word Tick} {F : Classifier Tick}
    (cold : ∀ e ∈ w, F e = false) : hits F w = 0 := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rw [hits,cold e (by simp),ih (fun f hf => cold f (List.mem_cons_of_mem _ hf))]
    rfl

include fit ready read in
theorem pathLift {w : Word Tick} (hw : Through (change G J r.R u.R) (Z.rel M) w) :
    ∃ t, Carries (fromChange h).send t w ∧ (L i).offer t := by
  obtain ⟨v,c,sw,all⟩ := hw.invert h
  rcases oneOrigin ready div sw (fun f hf => Z.sub M (all f hf)) with old|⟨p,hp,g⟩
  · exact ⟨v,c,readsOffers read _ sw old⟩
  let a := rows p.1 (div.parent _ hp.1)
  have each : ∀ f ∈ v, kept p (Z.cell p) f.1 f.2 :=
    fun f hf => localEdges div Z ready hp (g f hf) (all f hf)
  rcases fit p hp with ⟨gap,_⟩|⟨_,⟨o,tile⟩|⟨_,fallback⟩⟩
  · exact (a.brokenLift h (W:=p.2) gap ⟨hw.1,carriedEdges h c g⟩).2
  · rw [tile] at each
    exact ⟨v,c,o.legal sw each⟩
  · have cold : hits a.book.F v = 0 :=
      zeroHits (fun f hf => (fallback _ _ (g f hf)).mp (each f hf))
    exact ⟨v,c,a.book.native_offer a.stored ⟨sw,fun f hf =>
      a.book.forget (a.arcOfEdge (W:=p.2) (g f hf)),.inl (by omega)⟩⟩

/-- Path lists receive no additional word filter. Only the tables of
saved cycles are restricted, to honor their old native permissions. -/
def screen (h : Bounded G H J K r.R u.R)
    (rows : Rows (m k) i (L i) M) (div : Division M.rings (change G J r.R u.R) D)
    (Z : Split (change G J r.R u.R) D) (w : Word Tick) : Prop :=
  Through (change G J r.R u.R) (Z.rel M) w ∨
  ∃ p, ∃ hp : p ∈ D, RowChart.sliceWalk (change G J r.R u.R) p w ∧
    (rows p.1 (div.parent _ hp)).permitted (fromChange h) w

def sealLayer (h : Bounded G H J K r.R u.R)
    (rows : Rows (m k) i (L i) M) (div : Division M.rings (change G J r.R u.R) D)
    (Z : Split (change G J r.R u.R) D) (Y : Space d next) : Space d next :=
  {Y with cyclicWords := fun j w => Y.cyclicWords j w ∧ screen h rows div Z w}

include fit ready read in
theorem screenLift {w : Word Tick} (hw : screen h rows div Z w) :
    ∃ t, Carries (fromChange h).send t w ∧ (L i).offer t := by
  rcases hw with path|⟨p,hp,g,test⟩
  · exact pathLift h rows div Z fit ready read path
  · let a := rows p.1 (div.parent _ hp)
    exact a.permittedLift _ test (a.walk h (W:=p.2) g)

variable (packed : Complete u (Z.next M) W Y)
include packed in
theorem screenPair (e : Tick × Tick) (he : Y.offer [e]) : screen h rows div Z [e] := by
  rcases e with ⟨x,y⟩
  rcases (packed.exactPairs x y).mp he with path|⟨_,⟨p,hp,rfl⟩,_,_,guarded⟩
  · exact .inl ⟨True.intro,by simpa only [List.mem_singleton,forall_eq,Split.next,piece] using path⟩
  · have full := edges_weaken (fun _ hx => hx.1) guarded
    rw [edges_transport hp.2.2 h.transfer] at full
    refine .inr ⟨p,hp.1,⟨True.intro,?_⟩,(rows p.1 (div.parent _ hp.1)).permitted_one _ _⟩
    simpa only [List.mem_singleton,forall_eq,Split.next,piece] using full

include packed in
theorem pairs (x y : Tick) :
    (sealLayer h rows div Z Y).offer [(x,y)] ↔ protectedPairs (Z.next M) x y := by
  rw [← packed.exactPairs]
  constructor
  · rintro (nil|path|⟨j,cyc,tab,touch⟩)
    · exact .inl nil
    · exact .inr (.inl path)
    · exact .inr (.inr ⟨j,cyc,tab.imp And.left And.left,touch⟩)
  · intro hw
    have pass1 := screenPair h rows div Z packed _ hw
    have pass2 := screenPair h rows div Z packed (y,x) (Y.reverse hw)
    rcases hw with nil|path|⟨j,cyc,tab,touch⟩
    · exact .inl nil
    · exact .inr (.inl path)
    · exact .inr (.inr ⟨j,cyc,tab.imp (fun a => ⟨a,pass1⟩) (fun a => ⟨a,pass2⟩),touch⟩)

include fit ready read packed in
theorem sealedLift {w : Word Tick} (hw : (sealLayer h rows div Z Y).offer w) :
    ∃ t, Carries (fromChange h).send t w ∧ (L i).offer t := by
  rcases hw with nil|path|⟨_,_,tab,_⟩
  · subst w; exact ⟨[],True.intro,.inl rfl⟩
  · obtain ⟨sw,es⟩ := Y.path_read path
    exact pathLift h rows div Z fit ready read ⟨sw,fun f hf =>
      (packed.path _ _).mpr ⟨(es f hf).1,(es f hf).2.1⟩⟩
  · rcases tab with ⟨_,ok⟩|⟨_,ok⟩
    · exact screenLift h rows div Z fit ready read ok
    · obtain ⟨v,c,off⟩ := screenLift h rows div Z fit ready read ok
      exact ⟨back v,by simpa only [back_back] using carry_reverse c,(L i).reverse off⟩

end MISR.Integration.Destination.Native
