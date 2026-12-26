module
public import GlobalLanding
@[expose] public section

/-! Preserve authorizations on the resealed destination and recover
the exact atlas from the old one for every saved piece. -/
namespace MISR.Integration.Global
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (Ready)
open Lax610153.CycleDivision
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Destination Destination.Native Destination.Native.Reseal

variable {B : Cell} {A T : Source B} {N : Lax610153.Subdivision.Layout B}
    {G : Lax610153.Children.Family A N}
    {H : Lax610153.Transfer.Entry → Set ℝ}
    {J K : Lax610153.Transfer.Entry × Lax610153.Transfer.Entry → Set ℝ}
    {n k i z d : ℕ} {mate next : Tick → Option Tick} {L : ℕ → Space n mate}
    {r : Record A (m k) (s k)} {u : Record T (m k) (s k)}
    {M : Destination.Family (s k)} {D : Set (Slice (s k))}
    {W : Paths} {Y : Space d next}
    (h : Bounded G H J K r.R u.R)
    (div : Division M.rings (change G J r.R u.R) D)
    (Z : Split (change G J r.R u.R) D)
    (ready : Ready r M z)
    (a : Atlas (m k) i M)

def Safe {s m i : ℕ} {M : Destination.Family s} (a : Atlas m i M) (e : Tick × Tick) : Prop :=
  M.path e.1 e.2 ∨ ∃ C, ∃ hc : C ∈ M.rings, guard C e.1 e.2 ∧
    ((a C hc).flag e = false ∨ (a C hc).retain e)

include ready in
theorem atlas_exact
    (slots : ∀ p, ∀ hp : p ∈ D, ∀ live : saved (change G J r.R u.R) p,
      FullSlot ((a _ (div.parent p hp)).panel h (div.whole p hp) live) Y) :
    ∃ b : Atlas (m k) i (Z.next M), (∀ C hc, FullSlot (b C hc) Y) ∧
      ∀ p, ∀ hp : p ∈ D, ∀ live : saved (change G J r.R u.R) p,
        b _ ⟨p,⟨hp,live⟩,rfl⟩ = (a _ (div.parent p hp)).panel h (div.whole p hp) live := by
  let F := change G J r.R u.R
  let ring (p : Slice (s k)) := transport p.1 p.2 F
  have ex : ∀ C ∈ (Z.next M).rings, ∃ c : Chart (m k) i C, FullSlot c Y ∧
      ∀ p, ∀ hp : p ∈ D, ∀ live : saved F p, ∀ e : ring p = C,
        c = e ▸ (a _ (div.parent p hp)).panel h (div.whole p hp) live := by
    rintro _ ⟨p,⟨hp,live⟩,rfl⟩
    refine ⟨_,slots p hp live,?_⟩
    intro q hq live' eq
    obtain ⟨x,hx⟩ := live.1.band.nonempty
    have hit : occupies (ring p) (ring p).base ((ring p).row 0 x) :=
      ⟨x,hx,0,live.1.positive,rfl⟩
    have hit' : occupies (ring q) (ring q).base ((ring p).row 0 x) := by
      rw [show ring q = ring p from eq]
      exact hit
    obtain ⟨b,hb,bx⟩ := transport_position live.2 hit
    obtain ⟨c,hc,cx⟩ := transport_position live'.2 hit'
    have same := h.transfer.2 _ _ _ bx cx
    subst c
    have key := slice_unique ready div hp hq hb hc rfl
    subst q
    rfl
  choose b ok using ex
  exact ⟨b,fun C hc => (ok C hc).1,fun p hp live =>
    (ok _ ⟨p,⟨hp,live⟩,rfl⟩).2 p hp live rfl⟩

theorem hot_safe {C : Cycle (s k)} (c : Chart (m k) i C)
    {W : Set ℝ} (whole : wholePart C W) (live : saved (change G J r.R u.R) (C,W))
    {e f : Tick × Tick} (edge : piece (C,W) e.1 e.2)
    (hot : c.flag e = false ∨ c.authorized e)
    (sent : Sent (fromChange h).send e f) :
    (c.panel h whole live).flag f = false ∨ (c.panel h whole live).authorized f := by
  obtain ⟨x,y,_,s⟩ := c.trace.back_edge (W:=W) edge
  let b := c.panel h whole live
  have pass : Sent b.tr.send (x,y) f := ⟨compose s.1 sent.1,compose s.2 sent.2⟩
  rcases hot with cold|auth
  · exact .inl ((b.tr.paint _ _ _ _ _ pass.1 pass.2).symm.trans
      ((c.tr.paint _ _ _ _ _ s.1 s.2).trans cold))
  · exact .inr ((b.authorized_iff pass).mpr ((c.authorized_iff s).mp auth))

include ready in
theorem atlas_safe
    (slots : ∀ p, ∀ hp : p ∈ D, ∀ live : saved (change G J r.R u.R) p,
      FullSlot ((a _ (div.parent p hp)).panel h (div.whole p hp) live) Y)
    (fit : Fits a div Z) (why : Classified (change G J r.R u.R) D) :
    ∃ b : Atlas (m k) i (Z.next M), (∀ C hc, FullSlot (b C hc) Y) ∧
      ∀ e f, Safe a e → Sent (fromChange h).send e f → Safe b f := by
  obtain ⟨b,slot,exactly⟩ := atlas_exact h div Z ready a slots
  refine ⟨b,slot,?_⟩
  intro e f old sent
  have l := (change_iff h _ _).mp sent.1
  have rgt := (change_iff h _ _).mp sent.2
  rcases old with path|⟨C,hc,⟨z,hz,edge⟩,hot⟩
  · exact .inl ⟨_,_,l,rgt,.inl path⟩
  by_cases fixed : Stationary C e
  · obtain ⟨t,ht,fix,small⟩ := fixed
    obtain ⟨W,hw,tw⟩ := div.cover _ hc _ ht
    by_cases live : saved (change G J r.R u.R) (C,W)
    · have image := fixed_image h (a C hc).trace.valid (div.whole _ hw) live tw fix small sent
      exact .inr ⟨_,⟨(C,W),⟨hw,live⟩,rfl⟩,image.guard_edge,.inr (.inr image)⟩
    · have hp : (C,W) ∈ openedSet (change G J r.R u.R) D := ⟨hw,live⟩
      have big : piece (C,W) e.1 e.2 :=
        edges_weaken (fun _ hx => ⟨hx.1,(Set.singleton_subset_iff.mpr tw) hx.2⟩) small
      exact .inl ⟨_,_,l,rgt,.inr ⟨_,hp,(fit (C,W) hp).1 _ _ big
        (.inl (fixed_gap why hp tw fix))⟩⟩
  have hot : (a C hc).flag e = false ∨ (a C hc).authorized e :=
    hot.imp_right fun p => Or.resolve_right p fixed
  obtain ⟨W,hw,zw⟩ := div.cover _ hc _ hz
  have large : piece (C,W) e.1 e.2 :=
    edges_weaken (fun _ hx => ⟨hx.1,(div.whole _ hw).2.2.2 z zw hx.2⟩) edge
  by_cases live : saved (change G J r.R u.R) (C,W)
  · refine .inr ⟨_,⟨(C,W),⟨hw,live⟩,rfl⟩,?_,?_⟩
    · rw [guard_transport (div.whole _ hw) live.2 h.transfer]
      exact ⟨_,_,l,rgt,z,zw,edge⟩
    · rw [exactly (C,W) hw live]
      exact (hot_safe h (a C hc) (div.whole _ hw) live large hot sent).imp_right Or.inl
  · have hp : (C,W) ∈ openedSet (change G J r.R u.R) D := ⟨hw,live⟩
    exact .inl ⟨_,_,l,rgt,.inr ⟨_,hp,(fit (C,W) hp).1 _ _ large (.inr hot)⟩⟩

end MISR.Integration.Global
