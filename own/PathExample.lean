module
public import OldPath
public import LocalBatch
public import Priority

/-!
# A target with two different competitors

Each of two identical versions has six one-row paths at level zero.
Atoms 0, 1 and 2 join consecutive panels along a chain. Atom 1 competes
with both its neighbors. Atoms 3 and 4 reserve both tips of their
respective one-row paths for two independent interior resolutions.
-/
@[expose] public section
namespace MISR.Walk.Overlay.PathExample

abbrev C := Copy (Fin 6) Nat

def mate (_ : C) : Option C := none

def row (k : Fin 6) : Strip Nat (Fin 6) Nat where
  dom x := x = 0
  convex := by intro x y z hx hz xy yz; omega
  d := 0
  panel _ := k
  level _ x := x
  port _ := false
  oriented _ _ := Or.inl (by intro _ _ _ _ h; exact h)
  inject := by intro _ _ _ _ _ _ e; exact e
  image := by
    rintro _ _ x y z ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ xy yz
    exact ⟨y,by omega,rfl⟩
  cyclic := false

def layers (_ : Nat) : Layer Nat (Fin 6) Nat 6 mate where
  rows := row
  separate := by
    intro s i t k _ _ hi hk _ _ diff eq
    have same : s = t := congrArg Prod.fst eq
    change i ≤ 0 at hi
    change k ≤ 0 at hk
    exact diff.elim (fun h => h same) (fun h => h (by omega))
  links := by intro _ _ _ i h; exact False.elim (Nat.not_lt_zero i h)
  cyclicWords _ _ := False

def home (i : Fin 5) (r : Bool) : Fin 6 :=
  if i.val < 3 ∧ r = false then i.castSucc else i.succ

def pair (i : Fin 5) : PairMap Nat (Fin 6) Nat where
  dom x := x = 0
  convex := by intro x y z hx hz xy yz; omega
  panel := home i
  level _ x := x
  port := id
  order _ := Or.inl (by intro _ _ _ _ h; exact h)
  inject := by intro _ _ _ _ _ e; exact e

def pending (i : Fin 5) : Pending Nat 2 layers where
  pair := pair i
  free := by intros; rfl
  covered := by
    intro x hx r j _
    exact ⟨home i r,0,x,Nat.le_refl _,hx,rfl⟩
  path := by intro _ _ _ _ _ _ _ _ _; rfl

def key (i : Fin 5) : Signature 2 6 := fun _ r => (home i r,r)

theorem cell (i : Fin 5) : (pending i).cell (key i) 0 := by
  refine ⟨rfl,fun _ r => ⟨rfl,0,rfl,?_⟩⟩
  cases r <;> rfl

theorem matching (i k : Fin 5) (r s : Bool) (x y : Nat)
    (_ : (pending i).pair.dom x) (_ : (pending k).pair.dom y)
    (eq : (pending i).pair.tip r x = (pending k).pair.tip s y) :
    i = k ∧ r = s := by
  have rs : r = s := congrArg Prod.snd eq
  subst s
  have hh : home i r = home k r := congrArg (fun t : C => t.1.1) eq
  have inj : ∀ (a b : Fin 5) (q : Bool), home a q = home b q → a = b := by decide
  exact ⟨inj i k r hh,rfl⟩

theorem clear (i : Fin 5) (small : i.val < 3) (s : Signature 2 6) :
    ¬ (pending i).Internal s := by
  intro h
  obtain ⟨j,l,_,x,_,hx,_⟩ := ((pending i).internal_iff s).mp h
  have hx' : x = 0 := hx.1
  subst x
  have hs := (pending i).cell_unique hx (cell i)
  subst s
  change home i false = home i true at l
  have diff : ∀ a : Fin 5, a.val < 3 → home a false ≠ home a true := by decide
  exact diff i small l

def loop (i : Fin 5) (large : ¬ i.val < 3) : Batch (pending i) (key i) where
  reserve _ x := x = 0
  closed := by
    rintro r _ rfl
    refine ⟨cell i,0,0,r,i.succ,0,rfl,cell i,rfl,rfl,?_,?_⟩ <;>
      cases r <;> simp [pending,pair,PairMap.tip,layers,row,Strip.tip,Strip.side,home,large]
  pieces := []
  nodup := List.nodup_nil
  origin := by simp
  unique := by simp
  clear := by simp


def alone (i : Fin 5) (h : i.val < 3) : Batch (pending i) (key i) where
  reserve _ _ := False
  closed _ _ x := x.elim
  pieces := [pending i]
  nodup := by simp
  origin := by
    intro G hG t ht
    obtain rfl := List.mem_singleton.mp hG
    have t0 : t = 0 := ht
    subst t
    exact ⟨cell i, fun _ => ⟨rfl,id⟩⟩
  unique := by
    intro G hG D hD _ _ _
    exact (List.mem_singleton.mp hG).trans (List.mem_singleton.mp hD).symm
  clear := by
    intro G hG
    obtain rfl := List.mem_singleton.mp hG
    exact clear i h

def batch (i : Fin 5) : Batch (pending i) (key i) :=
  if h : i.val < 3 then alone i h else loop i h

theorem only_key (i : Fin 5) (s : Signature 2 6) {t : Nat} (ht : (pending i).cell s t) :
    s = key i := by
  have z : t = 0 := ht.1
  subst t
  exact (pending i).cell_unique ht (cell i)

def emptyBatch (i : Fin 5) (s : Signature 2 6) : Batch (pending i) s where
  reserve _ _ := False
  closed _ _ x := x.elim
  pieces := []
  nodup := List.nodup_nil
  origin := by simp
  unique := by simp
  clear := by simp

open scoped Classical
noncomputable def batches (i : Fin 5) (s : Signature 2 6) : Batch (pending i) s :=
  if h : s = key i then h.symm ▸ batch i else emptyBatch i s

theorem on_key (i : Fin 5) : batches i (key i) = batch i := by
  simp [batches]

theorem pieces (i : Fin 5) (s : Signature 2 6) (G : Pending Nat 2 layers) :
    G ∈ (batches i s).pieces ↔ s = key i ∧ i.val < 3 ∧ G = pending i := by
  by_cases e : s = key i
  · subst s
    rw [on_key]
    by_cases h : i.val < 3 <;> simp [batch,h,alone,loop]
  · simp [batches,e,emptyBatch]

theorem reserved (i : Fin 5) (s : Signature 2 6) (r : Bool) (t : Nat) :
    (batches i s).reserve r t ↔ s = key i ∧ 3 ≤ i.val ∧ t = 0 := by
  by_cases e : s = key i
  · subst s
    rw [on_key]
    by_cases h : i.val < 3
    · simp [batch,h,alone,Nat.not_le.mpr h]
    · simp [batch,h,loop,Nat.le_of_not_lt h]
  · simp [batches,e,emptyBatch]


theorem left (j : Nat) :
    (layers j).Across ((pending 1).pair.tip false 0) ((pending 0).pair.tip true 0) :=
  ⟨1,0,false,rfl,rfl,rfl,rfl⟩

theorem right (j : Nat) :
    (layers j).Across ((pending 1).pair.tip true 0) ((pending 2).pair.tip false 0) :=
  ⟨2,0,true,rfl,rfl,rfl,rfl⟩


/-- Equality in the probability bound for any instance with two
distinct competing labels. -/
theorem sharp_of_two {A : Type} (atoms : List A) (nd : atoms.Nodup)
    (full : ∀ a, a ∈ atoms) (a : A) (rival : A → Prop) (self : ¬ rival a)
    (two : ∀ x y z, rival x → rival y → rival z → x = y ∨ x = z ∨ y = z)
    {b c : A} (hb : rival b) (hc : rival c) (ne : b ≠ c) :
    0 < (Priority.orders atoms).length ∧
    (Priority.orders atoms).length = 3 * Priority.winsCount atoms a rival := by
  have ub := Priority.two_bound atoms nd rival two
  have bm := (Priority.rival_mem full).mpr hb
  have cm := (Priority.rival_mem full).mpr hc
  have len : (Priority.rivals atoms rival).length = 2 := by
    generalize Priority.rivals atoms rival = xs at ub bm cm ⊢
    match xs with
    | [] => contradiction
    | [x] => exact False.elim (ne ((List.mem_singleton.mp bm).trans (List.mem_singleton.mp cm).symm))
    | x :: y :: zs => simp only [List.length_cons] at ub ⊢; omega
  refine ⟨Priority.positive atoms,?_⟩
  rw [Priority.exact_count atoms nd full a rival self,len]

end MISR.Walk.Overlay.PathExample

