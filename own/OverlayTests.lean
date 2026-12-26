module
public import Bridge
public import Regression

/-!
# From actual reversed row charts to a two-return word

The long versions each use two rows of one strip. The short versions
use two distinct one-row strips. The pending map has two decreasing
legs on [-6,0], and the old strip coordinates decrease as well.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Example
open Opened
abbrev C := Copy Bool Int

def mate (a : C) : Option C :=
  if a.1.1 = a.2 then none else some ((!a.1.1,a.1.2),!a.2)

def row (j : Nat) (s : Fin 2) : Strip Int Bool Int where
  dom _ := s.val = 0 ∨ 3 ≤ j
  convex := by intro x y z h _ _ _; exact h
  d := if j < 3 then 1 else 0
  panel i := decide (s.val + i = 1)
  level _ u := -u
  port _ := false
  oriented _ _ := Or.inr (by intro x y _ _ h; change -y ≤ -x; omega)
  inject := by intro _ _ x y _ _ h; change -x = -y at h; omega
  image := by
    rintro i _ x y z ⟨u,h,_⟩ _ _ _
    exact ⟨-y,h,by omega⟩
  cyclic := false

def layers (j : Nat) : Layer Int Bool Int 2 mate where
  rows := row j
  separate := by
    intro s i t k u v hi hk hu hv diff eq
    have he := congrArg Prod.fst eq
    simp only [row,Strip.entry,decide_eq_decide] at hi hk hu hv he
    split at hi <;> split at hk <;> omega
  links := by
    intro s u hu i hi
    change i < (if j < 3 then 1 else 0) at hi
    change s.val = 0 ∨ 3 ≤ j at hu
    split at hi <;> try omega
    have hz : s = 0 := Fin.ext (by simp; omega)
    have h0 : i = 0 := by omega
    subst i s
    exact ⟨rfl,rfl⟩
  cyclicWords _ _ := False

def arc : PairMap Int Bool Int where
  dom := interval (-6) 0 true true
  convex := interval_convex .. 
  panel := id
  port := id
  level r t := if r then -t-1 else -t
  order r := Or.inr (by intro x y _ _ h; cases r <;> simp <;> omega)
  inject := by intro r x y _ _ e; split at e <;> omega

def key (j : Fin 6) (r : Bool) : Slot 2 :=
  (if j.val < 3 then 0 else if r then 1 else 0,r)

theorem end_at (j : Fin 6) (r : Bool) (t : Int) :
    (layers j.val).terminalAt (key j r) (arc.tip r t) := by
  refine ⟨rfl,-arc.level r t,?_,?_⟩
  · simp [layers,row,key]; by_cases h : 3 ≤ j.val <;> simp [h]
  · cases r <;> by_cases h : j.val < 3 <;>
      simp [layers,key,h,Strip.tip,Strip.side,Strip.lastRow,row,PairMap.tip,arc]

def pending : Pending Int 6 layers where
  pair := arc
  free := by intro x _ r; cases r <;> rfl
  covered := by
    intro x _ r j hj
    obtain ⟨u,hu,eq⟩ := (end_at ⟨j,hj⟩ r x).2
    have a := (layers j).terminal_row (s:=(key ⟨j,hj⟩ r).1) (r:=r) hu
    change ((layers j).rows (key ⟨j,hj⟩ r).1).tip r u = _ at eq
    rw [eq] at a
    exact ⟨_,_,_,a⟩
  path := by intro x _ r j _ s i u h; rfl

theorem whole {t : Int} (ht : -6 ≤ t ∧ t ≤ 0) : pending.cell key t :=
  ⟨ht,fun j r => end_at j r t⟩

def addr (r : Bool) (x : Int) := if r then -x-1 else -x

def flag : Classifier C := fun e =>
  (e.1.1.1 == e.1.2) && (e.2.1.1 == e.2.2) && (e.1.2 != e.2.2) &&
    (if e.1.2 then e.1.1.2 + 1 == e.2.1.2 else e.2.1.2 + 1 == e.1.1.2)

def blocks : Blocks Int Unit Int Unit 6 layers flag where
  pending _ := pending
  matching := by
    intro a c r s y z _ _ eq
    exact ⟨Subsingleton.elim _ _,congrArg Prod.snd eq⟩
  grid _ := Grid.unitTranslation
  width _ := 6
  positive _ := by decide
  arc _ := ()
  key _ := key
  start _ := false
  addr _ := addr
  inside := by
    intro b i x hi hx r
    apply whole
    change ¬ x < (i : Int) ∧ x < ((i+1 : Nat) : Int) at hx
    cases r <;> simp [addr] <;> omega
  separate := by
    intro b c r s x y _ _ _ _ _ _ _ h eq
    have he := leg_inj h
    subst s
    exact ⟨Subsingleton.elim _ _,by cases r <;> simp [addr] at eq <;> omega⟩
  witness _ := ⟨0,by decide⟩
  strip _ := 0
  direction _ := false
  param _ x := -x
  live := by intros; exact Or.inl rfl
  agree := by
    intro b i x _ _ r
    cases r <;> simp [pending,arc,PairMap.tip,addr,legAt,layers,Strip.tip,
      Strip.lastRow,Strip.side,row] <;> omega
  step := by intro b i x _ _; simp [addr,Grid.unitTranslation]; omega
  marked := by
    intro b i x _ _
    simp [pending,flag,PairMap.tip,arc,addr]
  old_flags := by
    intro a c h
    unfold mate at h
    split at h
    · contradiction
    · next ne => simp [flag,ne]

theorem first_span (j : Nat) (hj : j < 6) :
    blocks.atlas.span () j = if j < 3 then 1 else 0 := by
  change (if h : j < 6 then span key false ⟨j,h⟩ layers else 0) = _
  rw [dite_eq_left hj]
  rfl

theorem ordering (b : Unit) (j : Nat) :
    (∃ k, k < Test.P.size ∧ Test.P.atIdx k = j) ↔
      j < 6 ∧ blocks.atlas.span b j = blocks.atlas.d b := by
  cases b
  change (∃ k, k < 3 ∧ k = j) ↔ j < 6 ∧ blocks.atlas.span () j = 1
  by_cases hj : j < 6
  · rw [first_span j hj]; simp; omega
  · simp [hj]; omega

def system := blocks.atlas.withOrder (fun _ => Test.P) ordering
def run : Run system := ⟨(),0,Grid.unitTranslation.endpoint 0,2,4,by decide,by decide,false⟩
def word : Word C := [run.jump 0] ++ run.part 1 ++ [run.jump 1]

theorem cropped : run.contains word := ⟨run.part 0,run.part 2,by decide +kernel⟩
theorem allowed : run.permits 2 := by
  refine ⟨2,by decide,rfl,by decide,?_⟩
  change zone 3 2 2 = zone 3 2 4
  decide +kernel

theorem two_hits : hits flag word = 2 := by decide +kernel

theorem evidence :
    Nonempty (PhaseEvidence 6 (oldOffers layers) system.offers (matchOf mate) flag word) :=
  system.evidence system.covers_self 2 (by decide) word ⟨run,allowed,cropped⟩ (Nat.le_of_eq two_hits.symm)

theorem tuple :
    FixedBlockData 6 (oldOffers layers) system.offers flag word (run.part 1) Test.P 3 := by
  obtain ⟨i,lim,h⟩ := run.fixed system.covers_self cropped (Nat.le_of_eq two_hits.symm)
  change i + 2 ≤ 2 at lim
  have : i = 0 := by omega
  subst i
  exact h

end MISR.Walk.Overlay.Example
