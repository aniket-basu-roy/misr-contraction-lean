module
public import PhaseResult
public import Lax610153Proofs.TransportClock
@[expose] public section

/-! Exact transport of a whole saved slice. The base parameters are
unchanged. The two physical ports move together, including on endpoints. -/
namespace MISR.Integration.Destination.Native.Intact
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.ItineraryWindows Lax610153.Copies Lax610153.Returns
open Lax610153.Predecessor Lax610153.Subdivision Lax610153.Transfer Lax610153.Refinement
open MISR.Walk MISR.Walk.Overlay

variable {s : ℕ} {C : Cycle s} {W U : Set ℝ} {F : Lax610153.Walks.System}
  {i j : ℕ} {x y a b : Tick}

/-- The port transfer follows already from pointwise intactness.
The additional clock tests are only needed for regularity. -/
theorem both_ports (mf : PartialMatching F) (keep : intact C W F) : carries C W F := by
  intro i hi x hx
  obtain ⟨v,l,r,hl,hr⟩ := keep i hi x hx
  have ne : l ≠ r := by
    intro eq
    subst r
    have bad := congrArg Prod.snd (mf.2 _ _ _ hl hr)
    contradiction
  generalize C.row i x = u at *
  obtain ⟨p,d⟩ := u
  cases d
  · rw [mate_match (P:=F) mf hr]
    change F (p,false) (v,r) ∧ F (p,true) (v,!r)
    exact ⟨hr,Bool.eq_not_of_ne ne ▸ hl⟩
  · rw [mate_match (P:=F) mf hl]
    change F (p,true) (v,l) ∧ F (p,false) (v,!l)
    exact ⟨hl,Bool.eq_not_of_ne ne.symm ▸ hr⟩

theorem base_equiv (reg : Regular C) (whole : wholePart C W) :
    Set.BijOn time (part C W) W := by
  refine ⟨fun _ hx => hx.2,?_,?_⟩
  · intro x hx y hy eq
    have same := reg.band.fixed _ hx.1 _ hy.1
    exact Prod.ext (Prod.ext same.1 eq) same.2
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := whole.2.2.1 ht
    exact ⟨x,⟨hx,ht⟩,rfl⟩

theorem base_times (whole : wholePart C W) :
    time '' (transport C W F).base = W := by
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx.2
  · intro ht
    obtain ⟨x,hx,rfl⟩ := whole.2.2.1 ht
    exact ⟨x,⟨hx,ht⟩,rfl⟩

theorem step_iff :
    advance (transport C W F) x i y j ↔ advance C x i y j := Iff.rfl

theorem row_sent (live : saved F (C,W)) (hi : i < C.len) (hx : x ∈ part C W) :
    F (C.row i x) ((transport C W F).row i x) ∧
    F (other (C.row i x)) (other ((transport C W F).row i x)) :=
  live.2 i hi x hx

theorem row_equiv (live : saved F (C,W)) (mf : PartialMatching F) (hi : i < C.len) :
    Set.BijOn (mate F) (C.row i '' part C W)
      ((transport C W F).row i '' (transport C W F).base) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨u,hu,rfl⟩
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ eq
    have g := (live.2 i hi u hu).1
    change F (C.row i u) (mate F (C.row i u)) at g
    rw [eq] at g
    exact mf.2 _ _ _ g (live.2 i hi v hv).1
  · rintro _ ⟨u,hu,rfl⟩
    exact ⟨_,⟨u,hu,rfl⟩,rfl⟩

theorem at_copy (live : saved F (C,W)) (mf : PartialMatching F)
    (hx : occupies C (part C W) x) :
    F x (mate F x) ∧ F (other x) (other (mate F x)) ∧
    occupies (transport C W F) (transport C W F).base (mate F x) := by
  obtain ⟨u,hu,i,hi,eq⟩ := hx
  obtain ⟨f,g⟩ := row_sent live hi hu
  by_cases h : (C.row i u).2 = x.2
  · have e : C.row i u = x := Prod.ext eq h
    rw [← e,mate_match mf f]
    exact ⟨f,g,u,hu,i,hi,rfl⟩
  · have e : other (C.row i u) = x := Prod.ext eq (Bool.eq_not_of_ne (Ne.symm h)).symm
    rw [← e,mate_match mf g,twice,twice]
    exact ⟨g,f,u,hu,i,hi,rfl⟩

theorem mate_flip (live : saved F (C,W)) (mf : PartialMatching F)
    (hx : occupies C (part C W) x) : mate F (other x) = other (mate F x) :=
  mate_match mf (at_copy live mf hx).2.1

theorem copy_equiv (live : saved F (C,W)) (mf : PartialMatching F) :
    Set.BijOn (mate F) {x | occupies C (part C W) x}
      {x | occupies (transport C W F) (transport C W F).base x} := by
  refine ⟨fun _ hx => (at_copy live mf hx).2.2,?_,?_⟩
  · intro x hx y hy eq
    have g := (at_copy live mf hx).1
    rw [eq] at g
    exact mf.2 _ _ _ g (at_copy live mf hy).1
  · intro x hx
    obtain ⟨y,hy,g⟩ := transport_position live.2 hx
    exact ⟨y,hy,mate_match mf g⟩

theorem image_iff (mf : PartialMatching F) (xa : F x a) (yb : F y b)
    (P : Lax610153.Walks.System) : moved F P a b ↔ P x y := by
  constructor
  · rintro ⟨u,v,fu,fv,h⟩
    rwa [mf.2 _ _ _ fu xa,mf.2 _ _ _ fv yb] at h
  · exact fun e => ⟨_,_,xa,yb,e⟩

theorem edge_iff (live : saved F (C,W)) (mf : PartialMatching F) (xa : F x a) (yb : F y b) :
    edges (transport C W F) (transport C W F).base a b ↔ piece (C,W) x y := by
  rw [edges_transport live.2 mf]
  exact image_iff mf xa yb _

theorem restrict_base (sub : U ⊆ W) :
    part (transport C W F) U = part C U := by
  ext x
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,sub h.2⟩,h.2⟩⟩

/-- No alignment or endpoint ownership assumption on the smaller
restriction is needed, even if it is empty or a singleton. -/
theorem restrict_edge (live : saved F (C,W)) (mf : PartialMatching F) (sub : U ⊆ W) :
    edges (transport C W F) (part (transport C W F) U) = moved F (edges C (part C U)) := by
  rw [restrict_base sub]
  have h : carries C U F := fun i hi x hx => live.2 i hi x ⟨hx.1,sub hx.2⟩
  exact edges_transport h mf

/-- On a whole slice, old protection and the presence of the first port
are sufficient. No condition on which original block was used is needed. -/
theorem guard_iff (reg : Regular C) (whole : wholePart C W) (live : saved F (C,W))
    (mf : PartialMatching F) (xa : F x a) (yb : F y b) :
    guard (transport C W F) a b ↔ guard C x y ∧ occupies C (part C W) x := by
  rw [guard_transport whole live.2 mf,image_iff mf xa yb]
  constructor
  · rintro ⟨z,hz,e⟩
    exact ⟨⟨z,whole.2.2.1 hz,e⟩,edge_position
      (edges_weaken (fun _ h => ⟨h.1,whole.2.2.2 z hz h.2⟩) e)⟩
  · rintro ⟨⟨z,_,e⟩,u,hu,i,hi,ux⟩
    obtain ⟨v,hv,j,hj,vx⟩ := edge_position e
    obtain ⟨_,rfl⟩ := reg.unique _ hi _ hj _ hu.1 _ hv.1 (ux.trans vx.symm)
    have same := (block_partition_at (h:=C.h) (n:=C.num) C.shift z).2 _ hv.2
    exact ⟨time u,hu.2,by rw [← same]; exact e⟩

end MISR.Integration.Destination.Native.Intact
