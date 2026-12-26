module
public import DecisionTable

/-! # Why full leg images matter

Two plain pending maps on the natural numbers. The first uses every
level and the second only even levels. The image of the second terminal
has gaps. On the first atom, the competitor alternates at every step.
Even a finite cover by intervals with constant competitor is impossible.
This example concerns the weaker generic Pending interface.
-/
@[expose] public section
namespace MISR.Walk.Overlay.MissingFull

abbrev C := Copy (Fin 3) Nat

def mate (_ : C) : Option C := none

def row (k : Fin 3) : Strip Nat (Fin 3) Nat where
  dom _ := True
  convex := by intro _ _ _ _ _ _ _; exact True.intro
  d := 0
  panel _ := k
  level _ x := x
  port _ := false
  oriented _ _ := Or.inl (by intro _ _ _ _ h; exact h)
  inject := by intro _ _ _ _ _ _ e; exact e
  image := by intro _ _ _ y _ _ _ _ _; exact ⟨y,True.intro,rfl⟩
  cyclic := false

def layers (_ : Nat) : Layer Nat (Fin 3) Nat 3 mate where
  rows := row
  separate := by
    intro s i t k _ _ hi hk _ _ diff eq
    have same : s = t := congrArg Prod.fst eq
    change i ≤ 0 at hi
    change k ≤ 0 at hk
    exact diff.elim (fun h => h same) (fun h => h (by omega))
  links := by intro _ _ _ i h; exact False.elim (Nat.not_lt_zero i h)
  cyclicWords _ _ := False

def home (i r : Bool) : Fin 3 :=
  if i then (if r then 2 else 1) else (if r then 1 else 0)

def height (i : Bool) (x : Nat) := if i then 2*x else x

def pair (i : Bool) : PairMap Nat (Fin 3) Nat where
  dom _ := True
  convex := by intro _ _ _ _ _ _ _; exact True.intro
  panel := home i
  level _ := height i
  port := id
  order _ := Or.inl (by intro x y _ _ h; unfold height; split <;> omega)
  inject := by intro _ x y _ _ h; unfold height at h; split at h <;> omega

def pending (i : Bool) : Pending Nat 2 layers where
  pair := pair i
  free := by intros; rfl
  covered := fun x _ r _ _ => ⟨home i r,0,height i x,Nat.le_refl _,True.intro,rfl⟩
  path := by intro _ _ _ _ _ _ _ _ _; rfl

def key (i : Bool) : Signature 2 3 := fun _ r => (home i r,r)

theorem cell (i : Bool) (t : Nat) : (pending i).cell (key i) t := by
  refine ⟨True.intro,fun _ r => ⟨rfl,height i t,True.intro,?_⟩⟩
  cases r <;> rfl

theorem matching (i j r s : Bool) (x y : Nat)
    (eq : (pending i).pair.tip r x = (pending j).pair.tip s y) :
    i = j ∧ r = s ∧ x = y := by
  have rs : r = s := congrArg Prod.snd eq
  subst s
  have hh : home i r = home j r := congrArg (fun t : C => t.1.1) eq
  have inj : ∀ a b q, home a q = home b q → a = b := by decide
  have ij := inj i j r hh
  subst j
  exact ⟨rfl,rfl,(pair i).inject r _ _ True.intro True.intro
    (congrArg (fun t : C => t.1.2) eq)⟩

theorem plain (i : Bool) (s : Signature 2 3) : ¬ (pending i).Internal s := by
  intro h
  obtain ⟨j,l,_,x,_,hx,_⟩ := ((pending i).internal_iff s).mp h
  have hs := (pending i).cell_unique hx (cell i x)
  subst s
  change home i false = home i true at l
  cases i <;> contradiction

theorem sparse : ¬ (pending true).FullLegs := by
  intro h
  obtain ⟨x,_,g⟩ := h false (x:=0) (y:=1) (z:=2)
    ⟨0,True.intro,rfl⟩ ⟨1,True.intro,rfl⟩ (by decide) (by decide)
  change 2*x = 1 at g
  omega

theorem opposite (j : Fin 2) (t : Nat) :
    (pending true).farLevel (key true) j false t = 2*t := by
  have g := (pending true).far_level (key true) j false (cell true t)
  exact g.trans ((pending true).coordinate_spec j false t (cell true t)).2

theorem image_gap (j : Fin 2) :
    ¬ ConvexI (fun y => ∃ t, (pending true).cell (key true) t ∧
      (pending true).farLevel (key true) j false t = y) := by
  intro h
  obtain ⟨x,_,g⟩ := h (x:=0) (y:=1) (z:=2)
    ⟨0,cell true 0,opposite j 0⟩ ⟨1,cell true 1,opposite j 1⟩ (by decide) (by decide)
  rw [opposite] at g
  omega

/-- The first atom meets the second at the shared panel 1. -/
def faces (x : Nat) := ∃ (k : Fin 2) (y : Nat), (layers k.val).Across
  ((pending false).pair.tip true x) ((pending true).pair.tip false y)

theorem faces_iff (x : Nat) : faces x ↔ ∃ y, x = 2*y := by
  constructor
  · rintro ⟨k,y,v,u,b,_,_,e,g⟩
    have ux : u = x := congrArg (fun t : C => t.1.2) e
    have uy : u = 2*y := congrArg (fun t : C => t.1.2) g
    exact ⟨y,ux.symm.trans uy⟩
  · rintro ⟨y,rfl⟩
    exact ⟨0,y,1,2*y,true,rfl,True.intro,rfl,rfl⟩

theorem compete_iff (x : Nat) :
    (∃ (k : Fin 2) (r s : Bool) (y : Nat),
      (layers k.val).Across ((pending false).pair.tip r x) ((pending true).pair.tip s y)) ↔ faces x := by
  constructor
  · rintro ⟨k,r,s,y,v,u,b,_,_,e,g⟩
    have ux : u = x := congrArg (fun t : C => t.1.2) e
    have uy : u = 2*y := congrArg (fun t : C => t.1.2) g
    exact (faces_iff x).mpr ⟨y,ux.symm.trans uy⟩
  · rintro ⟨k,y,h⟩
    exact ⟨k,true,false,y,h⟩

theorem no_finite_refinement (l : List (Nat → Prop))
    (good : ∀ I ∈ l, ConvexI I ∧ ∀ x y, I x → I y → (faces x ↔ faces y)) :
    ∃ n, ∀ x, n ≤ x → ∀ I ∈ l, ¬ I x := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons I l ih =>
    obtain ⟨n,tail⟩ := ih (fun J h => good J (List.mem_cons_of_mem _ h))
    obtain ⟨conv,stable⟩ := good I List.mem_cons_self
    by_cases ex : ∃ u, I u
    · obtain ⟨u,hu⟩ := ex
      refine ⟨n+u+1,fun x hx J hJ h => ?_⟩
      rcases List.mem_cons.mp hJ with rfl|m
      · have e := stable u (u+1) hu (conv hu h (by omega) (by omega))
        rw [faces_iff,faces_iff] at e
        by_cases even : u % 2 = 0
        · obtain ⟨y,hy⟩ := e.mp ⟨u/2,by omega⟩
          omega
        · obtain ⟨y,hy⟩ := e.mpr ⟨(u+1)/2,by omega⟩
          omega
      · exact tail x (by omega) J m h
    · refine ⟨n,fun x hx J hJ h => ?_⟩
      rcases List.mem_cons.mp hJ with rfl|m
      · exact ex ⟨x,h⟩
      · exact tail x hx J m h

end MISR.Walk.Overlay.MissingFull

