module
public import Selection
public import Coherence
public import FixedTest
public import GapExample

/-!
# A shifted return on a decreasing strip, in either travel direction

The actual level tracks are t and t-1, for integer t in [0,n]. Old rows use
level -u. The two inverse addresses are -u and 1-u. At n=1 the overlap
contains only zero, even though the pending atom has two points.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Shift
open Opened Example

def pair (n : Nat) : PairMap Int Bool Int where
  dom := interval 0 n true true
  convex := interval_convex ..
  panel := id
  port := id
  level r x := if r then x-1 else x
  order r := Or.inl (by intro x y _ _ h; cases r <;> simp <;> omega)
  inject := by intro r x y _ _ e; cases r <;> simp at e <;> omega

theorem tip (n : Nat) (r : Bool) (x : Int) : (pair n).tip r x = arc.tip r (-x) := by
  cases r <;> simp [PairMap.tip,pair,arc]

def family (n : Nat) : Pending Int 6 layers where
  pair := pair n
  free := by intro x _ r; cases r <;> rfl
  covered := by
    intro x _ r j hj
    obtain ⟨u,hu,eq⟩ := (end_at ⟨j,hj⟩ r (-x)).2
    have a := (layers j).terminal_row (s:=(key ⟨j,hj⟩ r).1) (r:=r) hu
    change ((layers j).rows (key ⟨j,hj⟩ r).1).tip r u = _ at eq
    rw [eq] at a
    rw [tip]
    exact ⟨_,_,_,a⟩
  path := by intro x _ r j _ s i u h; rfl

theorem full (n : Nat) : (family n).FullLegs := by
  rintro r _ y _ ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩ l h
  change 0 ≤ x ∧ x ≤ (n : Int) at hx
  change 0 ≤ z ∧ z ≤ (n : Int) at hz
  refine ⟨if r then y+1 else y,?_⟩
  cases r <;> simp [family,pair,interval] at l h ⊢ <;> omega

theorem cell {n : Nat} {x : Int} (hx : 0 ≤ x ∧ x ≤ (n : Int)) : (family n).cell key x := by
  refine ⟨hx,fun j r => ?_⟩
  change (layers j.val).terminalAt (key j r) ((pair n).tip r x)
  rw [tip]
  exact end_at j r _

theorem image (n : Nat) (r : Bool) (u : Int) :
    (family n).imageAt key 0 r u ↔
      0 ≤ (if r then 1-u else -u) ∧ (if r then 1-u else -u) ≤ (n : Int) := by
  apply Iff.trans ((family n).imageAt_iff key 0 r u)
  constructor
  · rintro ⟨_,x,hx,e⟩
    have h : 0 ≤ x ∧ x ≤ (n : Int) := hx.1
    change (if r then x-1 else x) = -u at e
    cases r <;> simp at e ⊢ <;> omega
  · intro h
    refine ⟨Or.inl rfl,_,cell h,?_⟩
    cases r <;> simp [family,pair,layers,row] <;> omega

theorem overlap (n : Nat) (u : Int) : (family n).overlap key 0 u ↔
    1-(n : Int) ≤ u ∧ u ≤ 0 := by
  simp [Pending.overlap,image]
  omega

theorem conflict {n : Nat} (hn : 0 < n) : (family n).InternalAt key 0 :=
  ((family n).conflict_iff key 0).mpr ⟨rfl,rfl,0,(overlap n 0).mpr (by omega)⟩

theorem address {n : Nat} (hn : 0 < n) {u : Int}
    (hu : (family n).overlap key 0 u) (r : Bool) :
    (conflict hn).addr r u = if r then 1-u else -u := by
  have h := (image n r u).mp (Pending.at_leg hu r)
  symm
  apply (conflict hn).unique hu r (cell h)
  cases r <;> simp [family,pair,PairMap.tip,layers,key,row,Strip.tip,
    Strip.lastRow,Strip.side,legAt] <;> omega

/-- A singleton overlap does not imply a fixed return. -/
theorem moving_singleton :
    (∀ u, (family 1).overlap key 0 u ↔ u = 0) ∧
    (conflict (n:=1) (by decide)).addr false 0 = 0 ∧
    (conflict (n:=1) (by decide)).addr true 0 = 1 ∧
    (conflict (n:=1) (by decide)).rho false 0 ≠ 0 := by
  have h := (overlap 1 0).mpr (by decide)
  have a := address (by decide) h false
  have b := address (by decide) h true
  refine ⟨fun u => by rw [overlap]; omega,a,b,?_⟩
  intro fixed
  have e := ((conflict (n:=1) (by decide)).fixed_iff h).mp fixed
  rw [a,b] at e
  exact absurd e (by decide)

theorem none_at_zero (u : Int) : ¬ (family 0).overlap key 0 u := by
  rw [overlap]
  omega

def chart (n : Nat) (d : Bool) (x : Int) := if d then x+1-(n : Int) else -x

theorem chart_mem {n i : Nat} (hi : i < n) (d : Bool) {x : Int}
    (hx : Grid.unitTranslation.Own i x) : (family n).overlap key 0 (chart n d x) := by
  change ¬ x < (i : Int) ∧ x < ((i+1 : Nat) : Int) at hx
  rw [overlap]
  cases d <;> simp [chart] <;> omega

def plan {n : Nat} (hn : 0 < n) (d : Bool) :
    Interior Int Unit Int Unit 6 layers flag where
  pending _ := family n
  matching := by
    intro a c r s y z _ _ e
    exact ⟨Subsingleton.elim a c,congrArg Prod.snd e⟩
  grid _ := Grid.unitTranslation
  width _ := n
  positive _ := hn
  arc _ := ()
  key _ := key
  witness _ := 0
  common _ _ _ _ := rfl
  conflict _ := conflict hn
  start _ := d
  param _ := chart n d
  whole _ _ _ hi hx := chart_mem hi d hx
  disjoint := by
    intro b c x y _ _ _ _ _ _ _ _ e
    exact ⟨Subsingleton.elim b c,by cases d <;> simp [chart] at e <;> omega⟩
  orbit := by
    intro _ i x hi hx
    have a := chart_mem (Nat.lt_of_succ_lt hi) d hx
    have b := chart_mem hi d ((Grid.unitTranslation.own_step i x).mpr hx)
    apply ((conflict hn).rho_iff (!d) (Pending.at_leg a _) (Pending.at_leg b _)).mpr
    rw [address hn a,address hn b]
    cases d <;> simp [chart,Grid.unitTranslation] <;> omega
  fresh := by
    intro _ _ _ _ _ y _ _
    simp [family,pair,flag,PairMap.tip]
  old_flags := by
    intro a c h
    unfold mate at h
    split at h
    · contradiction
    · next ne => simp [flag,ne]

theorem inverse_on_grid {n : Nat} (hn : 0 < n) (d r : Bool) {x : Int} {i : Nat}
    (hi : i < n) (hx : Grid.unitTranslation.Own i x) :
    (plan hn d).blocks.addr () r x =
      if legAt d r then 1 - chart n d x else -chart n d x :=
  address hn (chart_mem hi d hx) (legAt d r)

theorem singleton_block (d : Bool) :
    let B := (plan (n:=1) (by decide) d).blocks
    B.addr () false 0 = (if d then 1 else 0) ∧
    B.addr () true 0 = (if d then 0 else 1) := by
  intro B
  have h : Grid.unitTranslation.Own 0 0 := Grid.unitTranslation.endpoint 0
  have e := inverse_on_grid (n:=1) (by decide) d false (by decide) h
  have f := inverse_on_grid (n:=1) (by decide) d true (by decide) h
  unfold B
  rw [e,f]
  cases d <;> decide

theorem ordering (d : Bool) (b : Unit) (j : Nat) :
    (∃ k, k < Test.P.size ∧ Test.P.atIdx k = j) ↔
      j < 6 ∧ (plan (n:=6) (by decide) d).blocks.atlas.span b j =
        (plan (n:=6) (by decide) d).blocks.atlas.d b := by
  change (∃ k, k < 3 ∧ k = j) ↔
    j < 6 ∧ (if h : j < 6 then span key (legAt d false) ⟨j,h⟩ layers else 0) = 1
  by_cases hj : j < 6
  · rw [dite_eq_left hj]
    change _ ↔ j < 6 ∧ (if j < 3 then 1 else 0) = (1 : Nat)
    by_cases h : j < 3 <;> simp [h,hj] <;> omega
  · simp [hj]; omega

noncomputable def sys (d : Bool) :=
  (plan (n:=6) (by decide) d).blocks.atlas.withOrder (fun _ => Test.P) (ordering d)

noncomputable def trip (d rev : Bool) : Run (sys d) :=
  ⟨(),0,Grid.unitTranslation.endpoint 0,2,4,by decide,by change 4 < 6; decide,rev⟩

theorem permit (d rev : Bool) : (trip d rev).permits 2 := by
  refine ⟨2,by change 2 < 3; decide,rfl,by change 2 ≠ 0; decide,?_⟩
  change zone 3 2 2 = zone 3 2 4
  decide +kernel

theorem two (d rev : Bool) : hits flag (trip d rev).path = 2 := by
  let t := trip d rev
  change hits flag (chain t.part t.jump 0 t.n) = t.n
  exact chain_hits (fun i _ h => (t.data i (by omega)).2.1) (fun i _ h => t.flagged i (by omega))

/-- Both physical choices of return and both directions of the old walk. -/
theorem phase (d rev : Bool) :
    Nonempty (PhaseEvidence 6 (oldOffers layers) (sys d).offers (matchOf mate)
      flag (trip d rev).path) := by
  have contains : (trip d rev).contains (trip d rev).path := ⟨[],[],by simp⟩
  exact (sys d).evidence (sys d).covers_self 2 (by decide) _
    ⟨trip d rev,permit d rev,contains⟩ (Nat.le_of_eq (two d rev).symm)

/-- The shifted return extends over every integer by u ↦ u+1. -/
theorem translation {n : Nat} (hn : 0 < n) {u : Int}
    (h : (family n).imageAt key 0 false u) : (conflict hn).rho false u = u+1 := by
  obtain ⟨x,hx,rfl⟩ := h
  rw [(conflict hn).rho_coordinate false hx]
  have a := ((family n).coordinate_spec 0 false x hx).2
  have b := ((family n).coordinate_spec 0 true x hx).2
  change -((family n).coordinate 0 false x hx) = x at a
  change -((family n).coordinate 0 true x hx) = x-1 at b
  change (family n).coordinate 0 true x hx = _
  omega

def candidate (w : Nat) : Candidates Unit (family 1) key 0 where
  conflict := conflict (by decide)
  grid _ := Grid.unitTranslation
  width _ := w+1
  positive _ := Nat.zero_lt_succ _
  start _ := true
  disjoint _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  extends_on _ _ h := translation (by decide) h

theorem flags (w : Nat) : (candidate w).Flags flag where
  distinct := by intro r t y z _ _ eq; exact congrArg Prod.snd eq
  old := by
    intro a c h
    unfold mate at h
    split at h
    · contradiction
    · next ne => simp [flag,ne]
  new := by
    intro b _ i u _ _ y _ _
    simp [family,pair,flag,PairMap.tip]

theorem keep_exact (w : Nat) : (candidate w).keep () ↔ w = 0 := by
  constructor
  · intro h
    have e := (candidate w).singleton_width
      (fun u hu => (moving_singleton.1 u).mp hu) h
    change w+1 = 1 at e
    omega
  · rintro rfl x ⟨i,hi,hx⟩
    change i < 0+1 at hi
    change ¬ x < (i : Int) ∧ x < ((i+1 : Nat) : Int) at hx
    exact (moving_singleton.1 x).mpr (by omega)

theorem selected_exact (w : Nat) (u : Int) :
    (∃ b i, i < ((candidate w).selected (flags w)).blocks.width b ∧
      (((candidate w).selected (flags w)).blocks.grid b).Own i u) ↔ w = 0 ∧ u = 0 := by
  rw [← (candidate w).selected_iff (flags w) u]
  constructor
  · rintro ⟨⟨⟩,h,a⟩
    exact ⟨(keep_exact w).mp h,(moving_singleton.1 u).mp (h u a)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨(),(keep_exact 0).mpr rfl,0,Nat.zero_lt_succ _,Grid.unitTranslation.endpoint 0⟩

end MISR.Walk.Overlay.Shift
