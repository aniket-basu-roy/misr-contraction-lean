module
public import IntactClock
@[expose] public section

/-! A native row chart gives an interval of source coordinates for each
whole slice. The same coordinates parameterize the transported rows. -/
namespace MISR.Integration.Destination.Native.Intact
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.ItineraryWindows Lax610153.Copies Lax610153.Schedules
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

variable {m i n s : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
    {C : Cycle s} {W : Set ℝ} {F : Lax610153.Walks.System}
    (a : RowChart m i L C) {j : ℕ} {x y : Tick}

theorem old_level (hx : x ∈ C.base) (hj : j < C.len) :
    (L.rows a.slot).level j (a.coord x) = time (C.row j x) :=
  congrArg (fun t : Tick => t.1.2) (a.row x hx j hj)

theorem coord_inj (reg : Regular C) : Set.InjOn a.coord C.base := by
  intro x hx y hy eq
  obtain ⟨c,hc,read⟩ := (reg.maps 0 reg.positive).read
  have t := (old_level a hx reg.positive).symm
  rw [eq,old_level a hy reg.positive,read x hx,read y hy] at t
  exact Mount.baseTime reg hx hy (hc.bij.1 t)

/-- The clipped coordinate interval has neither holes nor ambiguous
endpoints even if the old row reads in reverse orientation. -/
theorem coord_interval (reg : Regular C) (whole : wholePart C W) :
    (a.coord '' part C W).OrdConnected := by
  let S := L.rows a.slot
  have band := time_band
    (trimmed_row reg.band W whole.2.1 whole.2.2.1 whole.1 (reg.maps 0 reg.positive))
  constructor
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ t ⟨l,r⟩
  have ht : S.dom t := S.convex (a.live _ hx.1) (a.live _ hy.1) l r
  have read {u : Tick} (hu : u ∈ part C W) : S.level 0 (a.coord u) ∈
      time '' (C.row 0 '' part C W) :=
    ⟨_,⟨u,hu,rfl⟩,(old_level a hu.1 reg.positive).symm⟩
  have inLevel : S.level 0 t ∈ time '' (C.row 0 '' part C W) := by
    rcases S.oriented 0 (Nat.zero_le _) with up|down
    · exact band.out (read hx) (read hy)
        ⟨up (a.live _ hx.1) ht l,up ht (a.live _ hy.1) r⟩
    · exact band.out (read hy) (read hx)
        ⟨down ht (a.live _ hy.1) r,down (a.live _ hx.1) ht l⟩
  obtain ⟨_,⟨u,hu,rfl⟩,eq⟩ := inLevel
  exact ⟨u,hu,S.inject 0 (Nat.zero_le _) _ _ (a.live _ hu.1) ht
    ((old_level a hu.1 reg.positive).trans eq)⟩

theorem address_iff (reg : Regular C) (hx : x ∈ C.base) :
    a.coord x ∈ a.coord '' part C W ↔ time x ∈ W := by
  constructor
  · rintro ⟨y,hy,eq⟩
    have same := coord_inj a reg hy.1 hx eq
    subst y
    exact hy.2
  · exact fun h => ⟨_,⟨hx,h⟩,rfl⟩

noncomputable def basePoint (reg : Regular C) := atTime reg.band.nonempty.choose

theorem base_of_time (reg : Regular C) (hx : x ∈ C.base) :
    basePoint reg (time x) = x := by
  have fixed := reg.band.fixed _ reg.band.nonempty.choose_spec _ hx
  exact Prod.ext (Prod.ext fixed.1 rfl) fixed.2

theorem base_live (reg : Regular C) (whole : wholePart C W) {t : ℝ} (ht : t ∈ W) :
    basePoint reg t ∈ part C W := by
  obtain ⟨x,hx,rfl⟩ := whole.2.2.1 ht
  rw [base_of_time reg hx]
  exact ⟨hx,ht⟩

noncomputable def addr (reg : Regular C) (t : ℝ) := a.coord (basePoint reg t)
noncomputable def backTime (reg : Regular C) (u : ℝ) :=
  Function.invFun (reg.maps 0 reg.positive).read.choose ((L.rows a.slot).level 0 u)

theorem back_eq (reg : Regular C) (hx : x ∈ C.base) :
    backTime a reg (a.coord x) = time x := by
  obtain ⟨clock,read⟩ := (reg.maps 0 reg.positive).read.choose_spec
  rw [backTime,old_level a hx reg.positive,read x hx,Function.leftInverse_invFun clock.bij.1]

theorem round_trip (reg : Regular C) (whole : wholePart C W) :
    Set.BijOn (addr a reg) W (a.coord '' part C W) ∧
    Set.BijOn (backTime a reg) (a.coord '' part C W) W ∧
    (∀ t ∈ W, backTime a reg (addr a reg t) = t) ∧
    (∀ u ∈ a.coord '' part C W, addr a reg (backTime a reg u) = u) := by
  have f (t : ℝ) (h : t ∈ W) : addr a reg t ∈ a.coord '' part C W :=
    ⟨_,base_live reg whole h,rfl⟩
  have b (u : ℝ) (hu : u ∈ a.coord '' part C W) : backTime a reg u ∈ W := by
    obtain ⟨x,hx,rfl⟩ := hu
    rw [back_eq a reg hx.1]
    exact hx.2
  have l (t : ℝ) (ht : t ∈ W) : backTime a reg (addr a reg t) = t :=
    back_eq a reg (base_live reg whole ht).1
  have r (u : ℝ) (hu : u ∈ a.coord '' part C W) : addr a reg (backTime a reg u) = u := by
    obtain ⟨x,hx,rfl⟩ := hu
    rw [addr,back_eq a reg hx.1,base_of_time reg hx.1]
  refine ⟨⟨fun _ => f _,?_,fun _ hu => ⟨_,b _ hu,r _ hu⟩⟩,
    ⟨fun _ => b _,?_,fun _ ht => ⟨_,f _ ht,l _ ht⟩⟩,l,r⟩
  · intro u hu v hv eq
    exact (l _ hu).symm.trans ((congrArg _ eq).trans (l _ hv))
  · intro u hu v hv eq
    exact (r _ hu).symm.trans ((congrArg _ eq).trans (r _ hv))

/-- The forward and inverse addresses have the same orientation. Both
the orientation and all endpoint inclusions come from the old charts. -/
theorem address_order (reg : Regular C) (whole : wholePart C W) :
    (StrictMonoOn (addr a reg) W ∧ StrictMonoOn (backTime a reg) (a.coord '' part C W)) ∨
    (StrictAntiOn (addr a reg) W ∧ StrictAntiOn (backTime a reg) (a.coord '' part C W)) := by
  obtain ⟨f,_,left,_⟩ := round_trip a reg whole
  let S := L.rows a.slot
  have live : ∀ t ∈ a.coord '' part C W, S.dom t := by
    rintro _ ⟨x,hx,rfl⟩
    exact a.live _ hx.1
  have mono : StrictMonoOn (S.level 0) (a.coord '' part C W) ∨
      StrictAntiOn (S.level 0) (a.coord '' part C W) := by
    rcases S.oriented 0 (Nat.zero_le _) with up | down
    · left
      intro x hx y hy lt
      exact lt_of_le_of_ne (up (live _ hx) (live _ hy) lt.le)
        (fun eq => lt.ne (S.inject 0 (Nat.zero_le _) _ _ (live _ hx) (live _ hy) eq))
    · right
      intro x hx y hy lt
      exact lt_of_le_of_ne (down (live _ hx) (live _ hy) lt.le)
        (fun eq => lt.ne (S.inject 0 (Nat.zero_le _) _ _ (live _ hx) (live _ hy) eq.symm))
  have order : StrictMonoOn (backTime a reg) (a.coord '' part C W) ∨
      StrictAntiOn (backTime a reg) (a.coord '' part C W) := by
    rcases (clock_inv (reg.maps 0 reg.positive).read.choose_spec.1).mono with up|down <;>
      rcases mono with pos|neg
    · exact .inl fun _ hx _ hy lt => up (pos hx hy lt)
    · exact .inr fun _ hx _ hy lt => up (neg hx hy lt)
    · exact .inr fun _ hx _ hy lt => down (pos hx hy lt)
    · exact .inl fun _ hx _ hy lt => down (neg hx hy lt)
  rcases order with up|down
  · left
    refine ⟨?_,up⟩
    intro x hx y hy lt
    apply lt_of_not_ge
    intro le
    have bad := up.monotoneOn (f.1 hy) (f.1 hx) le
    rw [left _ hy,left _ hx] at bad
    exact lt.not_ge bad
  · right
    refine ⟨?_,down⟩
    intro x hx y hy lt
    apply lt_of_not_ge
    intro le
    have bad := down.antitoneOn (f.1 hx) (f.1 hy) le
    rw [left _ hy,left _ hx] at bad
    exact lt.not_ge bad

theorem row_at_address (reg : Regular C) (whole : wholePart C W) (live : saved F (C,W))
    (hj : j < C.len) {t : ℝ} (ht : t ∈ W) :
    F ((L.rows a.slot).entry (addr a reg t) j) (other ((transport C W F).row j (basePoint reg t))) ∧
    F (flip ((L.rows a.slot).entry (addr a reg t) j)) ((transport C W F).row j (basePoint reg t)) := by
  have hx := base_live reg whole ht
  rw [addr,a.row _ hx.1 _ hj,show flip (other (C.row j (basePoint reg t))) =
    C.row j (basePoint reg t) from twice _]
  exact (row_sent live hj hx).symm

theorem step_address (reg : Regular C) (whole : wholePart C W) {t u : ℝ} (ht : t ∈ W) (hu : u ∈ W) :
    backTime a reg (addr a reg u) = (transport C W F).h (backTime a reg (addr a reg t)) ↔
    u = C.h t := by
  rw [(round_trip a reg whole).2.2.1 _ hu,(round_trip a reg whole).2.2.1 _ ht]
  rfl

end MISR.Integration.Destination.Native.Intact
