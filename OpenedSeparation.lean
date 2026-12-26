module
public import OpenedPhaseLift
public import Destination
public import Lax610153Proofs.SliceSeparation
@[expose] public section

namespace MISR.Integration.Destination
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (Ready protectedPairs)
open Lax610153.CycleDivision
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {B : Cell} {A : Source B} {N : Lax610153.Subdivision.Layout B}
    {G : Lax610153.Children.Family A N}
    {H : Lax610153.Transfer.Entry → Set ℝ}
    {J K : Lax610153.Transfer.Entry × Lax610153.Transfer.Entry → Set ℝ}
    {R V : Ranges} {m s z : ℕ} {r : Record A m s}
    {M : Family s} {F P : Lax610153.Walks.System}
    {D : Set (Slice s)} {p : Slice s} {w u : Word Tick}

def Through (F P : Lax610153.Walks.System) (w : Word Tick) :=
  Switches flip w ∧ ∀ e ∈ w, moved F P e.1 e.2

private theorem propagate {Q : Lax610153.Walks.System}
    (step : ∀ a b c d, P a b → Q c d → flip b = c → P c d)
    (e : Tick × Tick) (v : Word Tick) (first : P e.1 e.2)
    (sw : Switches flip (e::v)) (ok : ∀ f ∈ e::v, Q f.1 f.2) :
    ∀ f ∈ e::v, P f.1 f.2 := by
  induction v generalizing e with
  | nil => simpa only [List.mem_singleton,forall_eq] using first
  | cons a v ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl|tail
    · exact first
    · exact ih a (step _ _ _ _ first (ok a (by simp)) sw.1) sw.2
        (fun g hg => ok g (List.mem_cons_of_mem _ hg)) f tail

/-- Separation happens in the preimage. In particular the chosen slice is
common to all edges, even when the target copies have different panels. -/
theorem oneOrigin (ready : Ready r M z) (div : Division M.rings F D)
    (sw : Switches flip u) (ok : ∀ e ∈ u, active M F D e.1 e.2) :
    (∀ e ∈ u, M.path e.1 e.2) ∨
      ∃ p ∈ openedSet F D, ∀ e ∈ u, piece p e.1 e.2 := by
  cases u with
  | nil => exact .inl (by simp)
  | cons e v =>
    rcases ok e (by simp) with path|⟨p,hp,edge⟩
    · refine .inl (propagate (Q:=active M F D) ?_ e v path sw ok)
      rintro a b c d prev (next|⟨q,hq,next⟩) same
      · exact next
      subst c
      exact (slice_away ready div hq.1 (edge_position next)
        (ready.paired.reverse _ _ prev) rfl).elim
    · refine .inr ⟨p,hp,propagate (Q:=active M F D) ?_ e v edge sw ok⟩
      intro a b c d prev next same
      subst c
      have occ : occupies p.1 (part p.1 p.2) b := edge_position (Or.symm prev)
      rcases next with path|⟨q,hq,tail⟩
      · exact (slice_away ready div hp.1 occ path rfl).elim
      · have eq := slice_unique ready div hp.1 hq.1 occ (edge_position tail) rfl
        exact eq.symm ▸ tail

variable (h : Bounded G H J K R V)

theorem Through.invert (hw : Through (change G J R V) P w) :
    ∃ u, Carries (fromChange h).send u w ∧ Switches flip u ∧ ∀ e ∈ u, P e.1 e.2 := by
  have graph : (fromChange h).walk (fun e => P e.1 e.2) w := by
    refine ⟨hw.1,?_⟩
    intro f hf
    obtain ⟨a,b,ha,hb,e⟩ := hw.2 f hf
    exact ⟨(a,b),e,(change_iff h _ _).mpr ha,(change_iff h _ _).mpr hb⟩
  obtain ⟨v,c,sw,ok,_⟩ := (fromChange h).invert graph
  exact ⟨v,c,sw,ok⟩

theorem carriedEdges (c : Carries (fromChange h).send u w)
    (src : ∀ e ∈ u, P e.1 e.2) :
    ∀ f ∈ w, moved (change G J R V) P f.1 f.2 := by
  obtain ⟨len,atIdx⟩ := carries_iff_sent.mp c
  intro f hf
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hf
  obtain ⟨a,b⟩ := atIdx j hj
  exact ⟨_,_,(change_iff h _ _).mp a,(change_iff h _ _).mp b,
    src (u[j]'(by omega)) (List.getElem_mem _)⟩

include h in
theorem splitActive (ready : Ready r M z) (div : Division M.rings (change G J R V) D)
    (hw : Through (change G J R V) (active M (change G J R V) D) w) :
    Through (change G J R V) M.path w ∨
      ∃ p ∈ openedSet (change G J R V) D, RowChart.sliceWalk (change G J R V) p w := by
  obtain ⟨v,c,sw,ok⟩ := hw.invert h
  rcases oneOrigin ready div sw ok with old|⟨p,hp,edges⟩
  · exact .inl ⟨hw.1,carriedEdges h c old⟩
  · exact .inr ⟨p,hp,hw.1,carriedEdges h c edges⟩

end MISR.Integration.Destination
