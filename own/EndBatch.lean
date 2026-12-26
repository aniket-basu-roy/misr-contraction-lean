module
public import EndStored

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
variable {X P : Type} [LE X] {m N : Nat}
    {mate : Copy P X → Option (Copy P X)} {L : Nat → Layer X P X N mate}

/-- A finite family of output lists using the common destination matching. -/
structure Component {P X : Type} [LE X] (next : Copy P X → Option (Copy P X)) where
  size : Nat
  layer : Layer X P X size next

namespace Component
variable {next : Copy P X → Option (Copy P X)}

def singleton {n : Nat} (G : Layer X P X n next) : Component next := ⟨n,G⟩

def apart (A B : Component next) := ∀ v, A.layer.covered v → ¬ B.layer.covered v

abbrev Record (P X : Type) [LE X] := Strip X P X × (Word (Copy P X) → Prop)

def record (A : Component next) (s : Fin A.size) : Record P X :=
  (A.layer.rows s,A.layer.cyclicWords s)

def entries (A : Component next) := (List.finRange A.size).map A.record

def flat (p : List (Component next)) := p.flatMap entries

theorem flat_size (p : List (Component next)) : (flat p).length = (p.map size).sum := by
  simp [flat,List.length_flatMap,entries]

theorem mem_entries (A : Component next) (r : Record P X) :
    r ∈ A.entries ↔ ∃ s, A.record s = r := by
  simp [entries]

theorem mem_flat (p : List (Component next)) (r : Record P X) :
    r ∈ flat p ↔ ∃ A ∈ p, ∃ s, A.record s = r := by
  simp only [flat,List.mem_flatMap,mem_entries]

def split (a b : Record P X) :=
  ∀ i j x y, i ≤ a.1.d → j ≤ b.1.d → a.1.dom x → b.1.dom y →
    (a.1.entry x i).1 ≠ (b.1.entry y j).1

theorem distinct {p : List (Component next)} (h : p.Pairwise apart) :
    (flat p).Pairwise split := by
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro A _
    refine List.pairwise_map.mpr (List.Pairwise.imp ?_ (List.nodup_finRange A.size))
    intro s t ne i j x y di dj dx dy
    exact A.layer.separate _ _ _ _ _ _ di dj dx dy (.inl ne)
  · refine List.Pairwise.imp ?_ h
    intro A B ab r hr q hq
    obtain ⟨u,rfl⟩ := (A.mem_entries r).mp hr
    obtain ⟨v,rfl⟩ := (B.mem_entries q).mp hq
    intro i j x y di dj dx dy eq
    exact ab _ ⟨u,i,x,di,dx,rfl⟩ ⟨v,j,y,dj,dy,eq.symm⟩

theorem separate {p : List (Component next)} (h : p.Pairwise apart)
    (u v : Fin (flat p).length) (i j : Nat) (x y : X)
    (di : i ≤ ((flat p).get u).1.d) (dj : j ≤ ((flat p).get v).1.d)
    (dx : ((flat p).get u).1.dom x) (dy : ((flat p).get v).1.dom y)
    (diff : u ≠ v ∨ i ≠ j) :
    (((flat p).get u).1.entry x i).1 ≠ (((flat p).get v).1.entry y j).1 := by
  have pw := List.pairwise_iff_getElem.mp (distinct h)
  rcases Nat.lt_trichotomy u.val v.val with lt|eq|gt
  · exact pw _ _ u.isLt v.isLt lt i j x y di dj dx dy
  · obtain rfl := Fin.ext eq
    obtain ⟨A,_,s,e⟩ := (mem_flat _ _).mp ((flat p).get_mem u)
    rw [← e] at di dj dx dy ⊢
    exact A.layer.separate s i s j x y di dj dx dy (.inr (diff.resolve_left (fun f => f rfl)))
  · exact Ne.symm (pw _ _ v.isLt u.isLt gt j i y x dj di dy dx)

def join (p : List (Component next)) (h : p.Pairwise apart) :
    Layer X P X (flat p).length next where
  rows i := ((flat p).get i).1
  separate a i b j := separate h a b i j
  links := by
    intro i x hx
    obtain ⟨A,_,s,e⟩ := (mem_flat _ _).mp ((flat p).get_mem i)
    rw [← e] at hx ⊢
    exact A.layer.links s x hx
  cyclicWords i := ((flat p).get i).2

variable (p : List (Component next)) (h : p.Pairwise apart)

theorem origin (i : Fin (flat p).length) :
    ∃ A ∈ p, ∃ s, (join p h).rows i = A.layer.rows s ∧
      (join p h).cyclicWords i = A.layer.cyclicWords s := by
  obtain ⟨A,a,s,e⟩ := (mem_flat _ _).mp ((flat p).get_mem i)
  exact ⟨A,a,s,congrArg Prod.fst e.symm,congrArg Prod.snd e.symm⟩

theorem included (A : Component next) (a : A ∈ p) (s : Fin A.size) :
    ∃ i, (join p h).rows i = A.layer.rows s ∧
      (join p h).cyclicWords i = A.layer.cyclicWords s := by
  obtain ⟨i,e⟩ := List.mem_iff_get.mp ((mem_flat p (A.record s)).mpr ⟨A,a,s,rfl⟩)
  exact ⟨i,congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem covered (v : P × X) :
    (join p h).covered v ↔ ∃ A ∈ p, A.layer.covered v := by
  constructor
  · rintro ⟨i,j,x,t⟩
    obtain ⟨A,a,s,e,_⟩ := origin p h i
    unfold Layer.rowAt at t
    rw [e] at t
    exact ⟨A,a,s,j,x,t⟩
  · rintro ⟨A,a,s,j,x,t⟩
    obtain ⟨i,e,_⟩ := included p h A a s
    exact ⟨i,j,x,by unfold Layer.rowAt; rw [e]; exact t⟩

end Component

end MISR.Walk.Overlay.Cyclic

