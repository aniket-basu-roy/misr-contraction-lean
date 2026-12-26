module
public import Overlay

/-!
# From an overlay to the opened-phase atlas

The first-slot length comes only from the overlay. Two different pending
parameters can represent the two ends of a single primitive traversal.
The moving-block placement therefore uses one address per end.
-/
@[expose] public section
namespace MISR.Walk.Overlay
open Opened

variable {U D P Y X K J : Type} [LE U] [LE D] [LE Y] [LT X] {N m : Nat}
  {mate : Copy P Y → Option (Copy P Y)} {L : Nat → Layer U P Y N mate}
  {F : Classifier (Copy P Y)}

def oldOffers (L : Nat → Layer U P Y N mate) : Offers (Copy P Y) :=
  fun j w => (L j).offer w

/-- One map and one nonempty overlay cell per selected moving block.
The cell may be shared by several blocks. The leg can be either end. -/
structure Placement (X K D : Type) [LT X] [LE D] (m : Nat)
    (L : Nat → Layer U P Y N mate) where
  grid : K → Grid X
  width : K → Nat
  positive : ∀ b, 0 < width b
  pending : K → Pending D m L
  key : K → Signature m N
  leg : K → Bool
  addr : K → X → D
  inside : ∀ b i x, i < width b → (grid b).Own i x →
    (pending b).cell (key b) (addr b x)

namespace Placement
variable (W : Placement X K D m L)

def pin (b : K) (x : X) := (W.pending b).pair.tip (W.leg b) (W.addr b x)
def length (b : K) (j : Nat) :=
  if h : j < m then span (W.key b) (W.leg b) ⟨j,h⟩ L else 0

theorem selected (b : K) : W.key b ∈ (W.pending b).atoms := by
  apply ((W.pending b).mem_atoms _).mpr
  exact ⟨_,W.inside b 0 _ (W.positive _) ((W.grid b).endpoint 0)⟩

/-- Literal type of the first-slot obligation. The moving grid need
only be placed inside the selected atom. No length data are supplied. -/
theorem first : ∀ b i x, i < W.width b → (W.grid b).Own i x → ∀ j, j < m →
    let t := W.pin b x
    (∃ v, oldOffers L j v ∧ Follows (matchOf mate) t v ∧ v.length = W.length b j) ∧
    (∀ v, oldOffers L j v → Follows (matchOf mate) t v → v.length ≤ W.length b j) := by
  intro b i x hi hx j hj
  rw [length,dite_eq_left hj]
  exact (W.pending b).maximum (W.inside b i x hi hx) ⟨j,hj⟩ (W.leg b)

end Placement

/-- A change of orientation simply exchanges the two physical ends. -/
def legAt (first r : Bool) := if r then !first else first

theorem leg_inj {a r s : Bool} (h : legAt a r = legAt a s) : r = s := by
  cases a <;> cases r <;> cases s <;> simp_all [legAt]

/-- A family of selected whole moving blocks inside a return overlap.
These data describe the placement and the actual primitive path of one
witness. All per-version length and witness information will be derived.
The disjointness of the pending matching is separate from disjointness
of parameter ranges on the same pending map. -/
structure Blocks (X K D J : Type) [LT X] [LE D] (m : Nat)
    (L : Nat → Layer U P Y N mate) (F : Classifier (Copy P Y)) where
  pending : J → Pending D m L
  matching : ∀ a c r s y z, (pending a).pair.dom y → (pending c).pair.dom z →
    (pending a).pair.tip r y = (pending c).pair.tip s z → a = c ∧ r = s
  grid : K → Grid X
  width : K → Nat
  positive : ∀ b, 0 < width b
  arc : K → J
  key : K → Signature m N
  start : K → Bool
  addr : K → Bool → X → D
  inside : ∀ b i x, i < width b → (grid b).Own i x → ∀ r,
    (pending (arc b)).cell (key b) (addr b r x)
  separate : ∀ b c r s x y i j, i < width b → j < width c →
    (grid b).Own i x → (grid c).Own j y →
    arc b = arc c → legAt (start b) r = legAt (start c) s →
    addr b r x = addr c s y → b = c ∧ x = y
  witness : K → Fin m
  strip : K → Fin N
  direction : K → Bool
  param : K → X → U
  live : ∀ b i x, i < width b → (grid b).Own i x →
    ((L (witness b).val).rows (strip b)).dom (param b x)
  agree : ∀ b i x, i < width b → (grid b).Own i x → ∀ r,
    (pending (arc b)).pair.tip (legAt (start b) r) (addr b r x) =
      ((L (witness b).val).rows (strip b)).tip (legAt (direction b) r) (param b x)
  step : ∀ b i x, i+1 < width b → (grid b).Own i x →
    addr b true x = addr b false ((grid b).f x)
  marked : ∀ b i x, i+1 < width b → (grid b).Own i x →
    let p := (pending (arc b)).pair
    let y := addr b true x
    F (p.tip false y,p.tip true y) = true ∧ F (p.tip true y,p.tip false y) = true
  old_flags : ∀ a c, mate a = some c → F (a,c) = false

theorem follows_unflagged {C : Type} {M : Matching C} {f : Classifier C}
    (old : ∀ a c, M.mate a = some c → f (a,c) = false) {t : C} {v : Word C}
    (h : Follows M t v) : hits f v = 0 := by
  induction v generalizing t with
  | nil => rfl
  | cons e v ih =>
    have hz : f e = false := by
      have he := old _ _ h.2.1
      rw [← h.1] at he
      exact he
    simp [hits,hz,ih h.2.2]

namespace Blocks
variable (B : Blocks X K D J m L F)

def place (r : Bool) : Placement X K D m L where
  grid := B.grid
  width := B.width
  positive := B.positive
  pending b := B.pending (B.arc b)
  key := B.key
  leg b := legAt (B.start b) r
  addr b := B.addr b r
  inside b i x hi hx := B.inside b i x hi hx r

def pin (b : K) (r : Bool) (x : X) := (B.place r).pin b x
def path (b : K) := (L (B.witness b).val).rows (B.strip b)
def prim (b : K) (x : X) := outward (matchOf mate)
    ((B.path b).entry (B.param b x)) (B.path b).d (B.direction b)

theorem pin_unique : ∀ b c r s x y i j, i < B.width b → j < B.width c →
    (B.grid b).Own i x → (B.grid c).Own j y →
    B.pin b r x = B.pin c s y → b = c ∧ r = s ∧ x = y := by
  intro b c r s x y i j hi hj hx hy eq
  have ax := (B.inside b i x hi hx r).1
  have ay := (B.inside c j y hj hy s).1
  obtain ⟨arc,leg⟩ := B.matching _ _ (legAt (B.start b) r) (legAt (B.start c) s) _ _ ax ay eq
  obtain ⟨bc,xy⟩ := B.separate _ _ _ _ _ _ _ _ hi hj hx hy arc leg
    ((B.pending (B.arc b)).pair.inject (legAt (B.start b) r) _ _ ax
      (by rw [arc]; exact ay) (by
        have el := congrArg (fun t : Copy P Y => t.1.2) eq
        change (B.pending (B.arc b)).pair.level (legAt (B.start b) r) (B.addr b r x) =
          (B.pending (B.arc c)).pair.level (legAt (B.start c) s) (B.addr c s y) at el
        rw [arc,leg] at el ⊢
        exact el))
  subst c
  exact ⟨rfl,leg_inj leg,xy⟩

theorem terminal_eq (b : K) (i : Nat) (x : X) (hi : i < B.width b)
    (hx : (B.grid b).Own i x) (r : Bool) : B.pin b r x =
      endCopy (matchOf mate) ((B.path b).entry (B.param b x)) (B.path b).d
        (legAt (B.direction b) r) :=
  (B.agree b i x hi hx r).trans ((B.path b).tip_eq mate _ _)

theorem pin_free (b : K) (i : Nat) (x : X) (hi : i < B.width b)
    (hx : (B.grid b).Own i x) (r : Bool) : mate (B.pin b r x) = none :=
  (B.pending (B.arc b)).free _ (B.inside b i x hi hx r).1 _

theorem prim_eq (b : K) (x : X) (r : Bool) :
    (if r then back (B.prim b x) else B.prim b x) =
    outward (matchOf mate) ((B.path b).entry (B.param b x)) (B.path b).d
      (legAt (B.direction b) r) := by
  cases r <;> cases h : B.direction b <;> simp [prim,h,legAt,outward,back_back]

theorem old (b : K) (i : Nat) (x : X) (hi : i < B.width b)
    (hx : (B.grid b).Own i x) (r : Bool) :
    let t := B.pin b r x
    let u := if r then back (B.prim b x) else B.prim b x
    u.length = (B.path b).d ∧ hits F u = 0 ∧ Follows (matchOf mate) t u ∧
    terminal (matchOf mate) t u = B.pin b (!r) x ∧ mate (B.pin b (!r) x) = none := by
  dsimp only
  have links := (L (B.witness b).val).links (B.strip b) _ (B.live b i x hi hx)
  have hwalk := outward_follows (M:=matchOf mate) flip_flip links (legAt (B.direction b) r)
  rw [B.prim_eq,B.terminal_eq b i x hi hx r]
  refine ⟨outward_length ..,follows_unflagged B.old_flags hwalk,hwalk,?_,B.pin_free b i x hi hx _⟩
  rw [B.terminal_eq b i x hi hx (!r)]
  have flipDir : legAt (B.direction b) (!r) = !(legAt (B.direction b) r) := by
    cases r <;> simp [legAt]
  rw [flipDir]
  exact outward_terminal flip_flip links _

theorem seen (b : K) : ∃ j, j < m ∧ oldOffers L j (B.prim b ((B.grid b).z 0)) := by
  let x := (B.grid b).z 0
  have hi := B.positive b
  have hx := (B.grid b).endpoint 0
  have live := B.live b 0 x hi hx
  have localPath := (B.pending (B.arc b)).path _ (B.inside b 0 x hi hx false).1
    (legAt (B.start b) false) _ (B.witness b).isLt
  rw [B.agree b 0 x hi hx false] at localPath
  have path := localPath (B.strip b) _ _ ((L (B.witness b).val).terminal_row
    (s:=B.strip b) (r:=legAt (B.direction b) false) live)
  refine ⟨_,(B.witness b).isLt,Or.inr (Or.inl ⟨_,path,_,live,B.direction b,[],[],?_⟩)⟩
  simp [prim,Blocks.path,x]

theorem fresh (b : K) (i : Nat) (x : X) (hi : i+1 < B.width b)
    (hx : (B.grid b).Own i x) :
    F (B.pin b true x,B.pin b false ((B.grid b).f x)) = true ∧
    F (B.pin b false ((B.grid b).f x), B.pin b true x) = true := by
  have h := B.marked b i x hi hx
  dsimp only [pin,Placement.pin,place,legAt] at *
  rw [← B.step b i x hi hx]
  cases B.start b <;> simp <;> first | exact h | exact h.symm

/-- This is the existing Atlas structure. Neither span nor first is an input. -/
def atlas : Atlas X (Copy P Y) K m (oldOffers L) (matchOf mate) F where
  grid := B.grid
  width := B.width
  positive := B.positive
  pin := B.pin
  unique := B.pin_unique
  prim := B.prim
  d b := (B.path b).d
  empty _ _ := Or.inl rfl
  reverse j _ _ h := (L j).reverse h
  old := B.old
  seen := B.seen
  span := (B.place false).length
  first := (B.place false).first
  fresh := B.fresh

theorem evidence :
    ∀ j, j < m → ∀ v, B.atlas.system.offers j v → 2 ≤ hits F v →
      Nonempty (PhaseEvidence m (oldOffers L) B.atlas.system.offers (matchOf mate) F v) :=
  B.atlas.evidence

end Blocks
end MISR.Walk.Overlay
