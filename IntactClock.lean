module
public import IntactTransport
@[expose] public section

/-! Each intact row has a reversible clock from its old reading to its
new reading. The domain time itself is unchanged by the transfer. -/
namespace MISR.Integration.Destination.Native.Intact
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.ItineraryWindows Lax610153.Copies Lax610153.Returns Lax610153.Schedules
open Lax610153.Predecessor Lax610153.Subdivision Lax610153.Transfer Lax610153.Refinement
open Lax610153.PositionTests

variable {s : ℕ} {C : Cycle s} {W : Set ℝ} {F : Lax610153.Walks.System}
  {i : ℕ} {x y : Tick}

/-- Unique base in a whole interval, including a singleton. -/
theorem base_at (reg : Regular C) (whole : wholePart C W) {t : ℝ} (ht : t ∈ W) :
    ∃! x ∈ part C W, time x = t := by
  obtain ⟨u,hu,rfl⟩ := (base_equiv reg whole).2.2 ht
  exact ⟨u,⟨hu,rfl⟩,fun _ hv => (base_equiv reg whole).2.1 hv.1 hu hv.2⟩

theorem backward (live : saved F (C,W)) (hi : i < C.len) :
    ∃ c : ℝ → ℝ, Clock c ∧ Clock (Function.invFun c) ∧
      ∀ x ∈ part C W, time ((transport C W F).row i x) = c (time x) ∧
        Function.invFun c (time ((transport C W F).row i x)) = time x := by
  obtain ⟨c,hc,read⟩ := (live.1.maps _ hi).read
  refine ⟨c,hc,clock_inv hc,fun x hx => ⟨read x hx,?_⟩⟩
  rw [read _ hx,Function.leftInverse_invFun hc.bij.1]

theorem between {c : ℝ → ℝ} (hc : Clock c) {x y z : ℝ} (l : x ≤ y) (r : y ≤ z) :
    min (c x) (c z) ≤ c y ∧ c y ≤ max (c x) (c z) := by
  rcases hc.mono with up|down
  · exact ⟨(min_le_left _ _).trans (up.monotone l),(up.monotone r).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (down.antitone r),(down.antitone l).trans (le_max_left _ _)⟩

theorem backward_at (live : saved F (C,W)) (hi : i < C.len)
    {y : ℝ} (hy : y ∈ time '' ((transport C W F).row i '' (transport C W F).base)) :
    ∃! x ∈ part C W, time ((transport C W F).row i x) = y := by
  obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hy
  refine ⟨x,⟨hx,rfl⟩,?_⟩
  rintro z ⟨hz,eq⟩
  obtain ⟨_,_,_,read⟩ := backward live hi
  have teq := (read z hz).2.symm.trans ((congrArg _ eq).trans (read x hx).2)
  have both := live.1.band.fixed z hz x hx
  exact Prod.ext (Prod.ext both.1 teq) both.2

theorem row_time (reg : Regular C) (live : saved F (C,W)) (hi : i < C.len) :
    ∃ c : ℝ → ℝ, Clock c ∧ Clock (Function.invFun c) ∧
      (∀ x ∈ part C W, time ((transport C W F).row i x) = c (time (C.row i x)) ∧
        Function.invFun c (time ((transport C W F).row i x)) = time (C.row i x)) ∧
      Set.BijOn c (time '' (C.row i '' part C W))
        (time '' ((transport C W F).row i '' (transport C W F).base)) := by
  obtain ⟨a,ha,old⟩ := (reg.maps i hi).read
  obtain ⟨b,hb,new⟩ := (live.1.maps i hi).read
  let c := fun t => b (Function.invFun a t)
  have hc : Clock c := clock_comp (clock_inv ha) hb
  have link (x : Tick) (hx : x ∈ part C W) :
      time ((transport C W F).row i x) = c (time (C.row i x)) := by
    unfold c
    rw [new x hx,old x hx.1,Function.leftInverse_invFun ha.bij.1]
  refine ⟨c,hc,clock_inv hc,fun x hx => ⟨link x hx,?_⟩,?_,hc.bij.1.injOn,?_⟩
  · rw [link _ hx,Function.leftInverse_invFun hc.bij.1]
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,link x hx⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,(link x hx).symm⟩

theorem row_intervals (reg : Regular C) (whole : wholePart C W)
    (live : saved F (C,W)) (hi : i < C.len) :
    (time '' (C.row i '' part C W)).OrdConnected ∧
    (time '' ((transport C W F).row i '' (transport C W F).base)).OrdConnected := by
  have src := trimmed_row reg.band W whole.2.1 whole.2.2.1 whole.1 (reg.maps i hi)
  have m := live.1.maps i hi
  obtain ⟨_,clock,read⟩ := m.read
  exact ⟨time_band src,time_band (band_image live.1.band m.fixed clock read)⟩

variable {B : Cell} {A : Source B} {N : Layout B} {G : Lax610153.Children.Family A N}
  {H : Entry → Set ℝ} {J K : Entry × Entry → Set ℝ} {R V : Ranges}

/-- Combine the upstream constant test and intactness criteria with the
exact relations and invertible time charts, simultaneously on all rows. -/
theorem from_tests (reg : Regular C) (whole : wholePart C W)
    (tr : Transfers G H J) (bd : Bounded G H J K R V)
    {partition : Set Cell → Set (Set ℝ)} (tests : TestPartition G J R V partition)
    (state : ∀ i < C.len, ∀ x ∈ C.base, (C.row i x).1.1 ∈ A.U ∧
      time (C.row i x) ∈ Set.Icc (R.lo (C.row i x).1.1) (R.hi (C.row i x).1.1))
    (constant : ∀ x ∈ part C W, ∀ y ∈ part C W, ∀ i < C.len,
      ∃ T ∈ partition (C.row i x).1.1, time (C.row i x) ∈ T ∧ time (C.row i y) ∈ T)
    (keep : intact C W (change G J R V)) :
    let F := change G J R V
    let D := transport C W F
    saved F (C,W) ∧ Set.BijOn time D.base W ∧ D.h = C.h ∧
    (∀ i < C.len, Set.BijOn (mate F) (C.row i '' part C W) (D.row i '' D.base) ∧
      ∃ c : ℝ → ℝ, Clock c ∧ Clock (Function.invFun c) ∧
        ∀ x ∈ part C W, time (D.row i x) = c (time (C.row i x)) ∧
          Function.invFun c (time (D.row i x)) = time (C.row i x)) ∧
    (∀ x y a b, F x a → F y b → (edges D D.base a b ↔ piece (C,W) x y) ∧
      (guard D a b ↔ guard C x y ∧ occupies C (part C W) x)) := by
  intro F D
  have live : saved F (C,W) := transport_clock reg whole tr bd tests state constant keep
  refine ⟨live,base_equiv reg whole,rfl,?_,fun _ _ _ _ xa yb =>
    ⟨edge_iff live bd.transfer xa yb,guard_iff reg whole live bd.transfer xa yb⟩⟩
  intro i hi
  obtain ⟨c,hc,inv,eq,_⟩ := row_time reg live hi
  exact ⟨row_equiv live bd.transfer hi,c,hc,inv,eq⟩

end MISR.Integration.Destination.Native.Intact
