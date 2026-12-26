module
public import OverlayTests

/-!
# A singleton forced by the second terminal in a different version

The first terminal is at x and the second at -x. Version zero splits
the first panel at -2. Version one isolates zero on the second panel.
At this singleton only, the second terminal sees a one-link old path
in version one. An overlay that ignored this leg would give a false
constant-length conclusion.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Boundary

abbrev C := Copy Nat Int

def mate (a : C) : Option C :=
  if a = ((1,0),true) then some ((2,0),false)
  else if a = ((2,0),false) then some ((1,0),true) else none

def region (j s : Nat) (u : Int) : Prop :=
  (j = 0 ∧ ((s = 0 ∧ u ≤ -2) ∨ (s = 1 ∧ -2 < u) ∨ s = 2 ∨ (s = 3 ∧ u = 0))) ∨
  (0 < j ∧ (s = 0 ∨ (s = 1 ∧ u < 0) ∨ (s = 2 ∧ u = 0) ∨ (s = 3 ∧ 0 < u)))

def home (j s : Nat) :=
  if j = 0 then (if s < 2 then 0 else s-1) else (if s = 0 then 0 else 1)

def row (j : Nat) (s : Fin 4) : Strip Int Nat Int where
  dom := region j s.val
  convex := by
    intro x y z hx hz xy yz
    unfold region at *
    omega
  d := if 0 < j ∧ s.val = 2 then 1 else 0
  panel i := home j s.val + i
  level _ u := u
  port _ := false
  oriented := by intro i _; left; intro x y _ _ h; exact h
  inject := by intro _ _ _ _ _ _ e; exact e
  image := by
    rintro i _ x y z ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ xy yz
    refine ⟨y,?_,rfl⟩
    unfold region at *
    omega
  cyclic := false

set_option maxHeartbeats 800000 in
def layers (j : Nat) : Layer Int Nat Int 4 mate where
  rows := row j
  separate := by
    intro s i t k u v hi hk hu hv diff eq
    have level : u = v := congrArg Prod.snd eq
    subst v
    have panels := congrArg Prod.fst eq
    simp only [row,Strip.entry,home,region] at hi hk hu hv panels
    have ss : s.val = t.val ∧ i = k := by
      by_cases hz : j = 0
      · subst j
        simp only [Nat.lt_irrefl,true_and,false_and,or_false,ite_true,ite_false] at hi hk hu hv panels
        split at panels <;> split at panels <;> omega
      · have hj : 0 < j := by omega
        simp only [hz,hj,true_and,false_and,false_or,ite_false] at hi hk hu hv panels
        split at panels <;> split at panels <;> split at hi <;> split at hk <;> omega
    exact diff.elim (fun h => h (Fin.ext ss.1)) (fun h => h ss.2)
  links := by
    intro s u hu i hi
    change i < (if 0 < j ∧ s.val = 2 then 1 else 0) at hi
    change region j s.val u at hu
    split at hi
    · next h =>
      have hj : j ≠ 0 := by omega
      have hs : s.val = 2 := by omega
      have h0 : i = 0 := by omega
      have he : u = 0 := by unfold region at hu; omega
      subst i u
      simp [Strip.entry,flip,row,home,hj,hs,mate]
    · omega
  cyclicWords _ _ := False

def pair : PairMap Int Nat Int where
  dom := interval (-3) 3 true true
  convex := interval_convex ..
  panel r := if r then 1 else 0
  port _ := false
  level r x := if r then -x else x
  order := by
    intro r
    cases r
    · left; intro x y _ _ h; exact h
    · right; intro x y _ _ h; change -y ≤ -x; omega
  inject := by intro r x y _ _ h; cases r <;> simp at h <;> omega

def key (x : Int) (j : Fin 2) (r : Bool) : Slot 4 :=
  (if j.val = 0 then
    (if r then 2 else if x ≤ -2 then 0 else 1)
  else if r then (if x > 0 then 1 else if x = 0 then 2 else 3) else 0,false)

theorem end_at (x : Int) (j : Fin 2) (r : Bool) :
    (layers j.val).terminalAt (key x j r) (pair.tip r x) := by
  refine ⟨rfl,pair.level r x,?_,?_⟩
  · cases r <;> by_cases hz : j.val = 0 <;> simp [layers,row,region,key,pair,hz] <;>
      (repeat' first | split) <;> (try simp) <;> omega
  · cases r <;> by_cases hz : j.val = 0 <;>
      simp [layers,row,home,key,pair,hz,Strip.tip,Strip.lastRow,Strip.side,PairMap.tip] <;>
      (repeat' first | split) <;> simp

def pending : Pending Int 2 layers where
  pair := pair
  free := by intro x _ r; cases r <;> simp [mate,PairMap.tip,pair]
  covered := by
    intro x _ r j hj
    obtain ⟨u,hu,eq⟩ := (end_at x ⟨j,hj⟩ r).2
    have a := (layers j).terminal_row (s:=(key x ⟨j,hj⟩ r).1) (r:=false) hu
    change ((layers j).rows (key x ⟨j,hj⟩ r).1).tip false u = _ at eq
    rw [eq] at a
    exact ⟨_,_,_,a⟩
  path := by intro x _ r j _ s i u h; rfl

theorem at_point {x : Int} (hx : -3 ≤ x ∧ x ≤ 3) : pending.cell (key x) x :=
  ⟨hx,end_at x⟩

theorem singleton (x : Int) : pending.cell (key 0) x ↔ x = 0 := by
  constructor
  · intro h
    obtain ⟨_,u,hu,he⟩ := h.2 ⟨1,by decide⟩ true
    change region 1 2 u at hu
    have eq : u = -x := congrArg (fun t : C => t.1.2) he
    unfold region at hu
    omega
  · rintro rfl
    exact at_point (by decide)

theorem singleton_listed : key 0 ∈ pending.atoms :=
  (pending.mem_atoms _).mpr ⟨0,(singleton _).mpr rfl⟩

theorem first_leg_agrees (j : Fin 2) : key (-1) j false = key 0 j false := by
  by_cases h : j.val = 0 <;> simp [key,h]

theorem other_leg_differs : key (-1) 1 true ≠ key 0 1 true := by decide +kernel

theorem length_at_zero :
    MaxOut (matchOf mate) (layers 1).offer (pair.tip true 0) 1 :=
  pending.maximum ((singleton _).mpr rfl) ⟨1,by decide⟩ true

theorem length_off_zero {x : Int} (hx : -3 ≤ x ∧ x ≤ 3) (ne : x ≠ 0) :
    MaxOut (matchOf mate) (layers 1).offer (pair.tip true x) 0 := by
  have h := pending.maximum (at_point hx) ⟨1,by decide⟩ true
  have l : span (key x) true ⟨1,by decide⟩ layers = 0 := by
    by_cases pos : x > 0 <;> simp [span,layers,row,key,pos,ne] <;> decide
  rw [l] at h
  exact h

end MISR.Walk.Overlay.Boundary
