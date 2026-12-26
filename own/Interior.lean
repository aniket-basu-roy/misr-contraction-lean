module
public import ReturnOrder

/-!
# Put selected whole blocks into the original Blocks interface

The input retains the grid geometry. It contains neither an address
function nor any proof about address values. The coordinate param can
be the identity or a reparametrization of the physical grid.
-/
@[expose] public section
namespace MISR.Walk.Overlay
open Opened

variable {U D P Y X K J : Type} [LE U] [LE D] [LE Y] [LT X] {N m : Nat}
  {mate : Copy P Y → Option (Copy P Y)} {L : Nat → Layer U P Y N mate}
  {F : Classifier (Copy P Y)}

/-- An interior block is selected before taking any inverse addresses.
One witness is used per returning atom. At an internal boundary the
right-moving grid realizes the return from the exit leg to the entry leg. -/
structure Interior (X K D J : Type) [LT X] [LE D] (m : Nat)
    (L : Nat → Layer U P Y N mate) (F : Classifier (Copy P Y)) where
  pending : J → Pending D m L
  matching : ∀ a c r s y z, (pending a).pair.dom y → (pending c).pair.dom z →
    (pending a).pair.tip r y = (pending c).pair.tip s z → a = c ∧ r = s
  grid : K → Grid X
  width : K → Nat
  positive : ∀ b, 0 < width b
  arc : K → J
  key : K → Signature m N
  witness : K → Fin m
  common : ∀ b c, arc b = arc c → key b = key c → witness b = witness c
  conflict : ∀ b, (pending (arc b)).InternalAt (key b) (witness b)
  start : K → Bool
  param : K → X → U
  whole : ∀ b i x, i < width b → (grid b).Own i x →
    (pending (arc b)).overlap (key b) (witness b) (param b x)
  disjoint : ∀ b c x y i k, i < width b → k < width c →
    (grid b).Own i x → (grid c).Own k y →
    arc b = arc c → key b = key c → param b x = param c y → b = c ∧ x = y
  orbit : ∀ b i x, i+1 < width b → (grid b).Own i x →
    (conflict b).rho (!(start b)) (param b x) = param b ((grid b).f x)
  fresh : ∀ b i x, i+1 < width b → (grid b).Own i x →
    ∀ y (hy : (pending (arc b)).cell (key b) y),
    (pending (arc b)).coordinate (witness b) (!(start b)) y hy = param b x →
    let p := (pending (arc b)).pair
    F (p.tip false y,p.tip true y) = true ∧ F (p.tip true y,p.tip false y) = true
  old_flags : ∀ a c, mate a = some c → F (a,c) = false

namespace Interior
variable (B : Interior X K D J m L F)

def strip (b : K) := (B.key b (B.witness b) false).1

def direction (b : K) := legAt (B.key b (B.witness b) false).2 (B.start b)

noncomputable def addr (b : K) (r : Bool) (x : X) :=
  (B.conflict b).addr (legAt (B.start b) r) (B.param b x)

theorem inside (b : K) (i : Nat) (x : X) (hi : i < B.width b)
    (hx : (B.grid b).Own i x) (r : Bool) :
    (B.pending (B.arc b)).cell (B.key b) (B.addr b r x) :=
  (B.conflict b).inside (B.whole b i x hi hx) _

theorem live (b : K) (i : Nat) (x : X) (hi : i < B.width b)
    (hx : (B.grid b).Own i x) :
    ((L (B.witness b).val).rows (B.strip b)).dom (B.param b x) :=
  Pending.InternalAt.live (B.whole b i x hi hx)

theorem leg_comp (a b r : Bool) : legAt a (legAt b r) = legAt (legAt a b) r := by
  cases a <;> cases b <;> cases r <;> rfl

theorem agree (b : K) (i : Nat) (x : X) (hi : i < B.width b)
    (hx : (B.grid b).Own i x) (r : Bool) :
    (B.pending (B.arc b)).pair.tip (legAt (B.start b) r) (B.addr b r x) =
      ((L (B.witness b).val).rows (B.strip b)).tip (legAt (B.direction b) r) (B.param b x) := by
  have h := (B.conflict b).agree (B.whole b i x hi hx) (legAt (B.start b) r)
  rw [leg_comp] at h
  exact h

/-- Equal inverse addresses force the same cell, hence the same witness
and the same primitive parameter. Only grid disjointness remains. -/
theorem separate (b c : K) (r t : Bool) (x y : X) (i k : Nat)
    (hi : i < B.width b) (hk : k < B.width c)
    (hx : (B.grid b).Own i x) (hy : (B.grid c).Own k y)
    (a : B.arc b = B.arc c) (e : legAt (B.start b) r = legAt (B.start c) t)
    (same : B.addr b r x = B.addr c t y) : b = c ∧ x = y := by
  have hb := B.inside b i x hi hx r
  have hc := B.inside c k y hk hy t
  rw [a,same] at hb
  have key := (B.pending (B.arc c)).cell_unique hb hc
  apply B.disjoint b c x y i k hi hk hx hy a key
  have left := B.whole b i x hi hx
  have right := B.whole c k y hk hy
  have coherent := B.common b c a key
  rw [a,key,coherent] at left
  apply (B.conflict c).addr_inj (legAt (B.start c) t)
    (Pending.at_leg left _) (Pending.at_leg right _)
  unfold addr at same
  have eq (p q : Pending D m L) (s v : Signature m N) (j l : Fin m)
      (hp : p.InternalAt s j) (hq : q.InternalAt v l) (r t : Bool) (u : U)
      (ap : p = q) (asv : s = v) (aj : j = l) (ar : r = t) :
      hp.addr r u = hq.addr t u := by subst q; subst v; subst l; subst t; rfl
  exact (eq _ _ _ _ _ _ (B.conflict b) (B.conflict c) _ _ _ (congrArg B.pending a)
    key coherent e).symm.trans same

theorem step (b : K) (i : Nat) (x : X) (hi : i+1 < B.width b)
    (hx : (B.grid b).Own i x) :
    B.addr b true x = B.addr b false ((B.grid b).f x) := by
  have h := B.whole b i x (by omega) hx
  have k := B.whole b (i+1) _ hi (((B.grid b).own_step i x).mpr hx)
  have e := ((B.conflict b).rho_iff (!(B.start b)) (Pending.at_leg h _)
    (Pending.at_leg k _)).mp (B.orbit b i x hi hx)
  rw [Bool.not_not] at e
  exact e

/-- The existing structure has not been altered. -/
noncomputable def blocks : Blocks X K D J m L F where
  pending := B.pending
  matching := B.matching
  grid := B.grid
  width := B.width
  positive := B.positive
  arc := B.arc
  key := B.key
  start := B.start
  addr := B.addr
  inside := B.inside
  separate := B.separate
  witness := B.witness
  strip := B.strip
  direction := B.direction
  param := B.param
  live := B.live
  agree := B.agree
  step := B.step
  marked b i x hi hx := B.fresh b i x hi hx _
    (B.inside b i x (Nat.lt_of_succ_lt hi) hx true)
    ((B.conflict b).recover (B.whole b i x (Nat.lt_of_succ_lt hi) hx) (!(B.start b)))
  old_flags := B.old_flags

theorem evidence :
    ∀ j, j < m → ∀ v, B.blocks.atlas.system.offers j v → 2 ≤ hits F v →
      Nonempty (PhaseEvidence m (oldOffers L) B.blocks.atlas.system.offers (matchOf mate) F v) :=
  B.blocks.evidence

end Interior
end MISR.Walk.Overlay
