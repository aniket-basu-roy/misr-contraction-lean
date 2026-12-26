module
public import StaggerLoop
public import PathRead

/-! # Recovering a primitive edge from its physical source

On a single restricted strip a physical source fixes its old list and
its old parameter. This is true even for the reverse direction of an
edge and for a restriction consisting of one parameter.
-/
@[expose] public section
namespace MISR.Walk.Overlay

variable {X P : Type} [LE X] {N : Nat} {mate : Copy P X → Option (Copy P X)}

/-- Recover the exact parameter from row ownership, with no appeal to
the common matching at a terminal copy. -/
theorem Layer.adj_of_source (G : Layer X P X N mate) {s : Fin N} {i : Nat} {t : X}
    {z v : Copy P X} (row : G.rowAt s i t z.1) (edge : G.Primitive z v) :
    (G.rows s).Adj t z v := by
  obtain ⟨a,x,hx,j,hj,e⟩ := edge
  have src : ∃ d, G.rowAt a d x z.1 := by
    rcases e with ⟨eq,_⟩|⟨eq,_⟩
    · exact ⟨j,Nat.le_of_lt hj,hx,by rw [eq]; rfl⟩
    · exact ⟨j+1,hj,hx,congrArg Prod.fst eq.symm⟩
  obtain ⟨_,src⟩ := src
  obtain ⟨rfl,_,rfl⟩ := G.row_unique row src
  exact ⟨j,hj,e⟩

namespace Plan.Round
variable {J : Type} {m : Nat} {L : Nat → Layer X P X N mate} {B : Plan J X m L}
    (R : Round B) [Std.IsLinearOrder X]

theorem local_edge (k : Fin m) (a : Label J m N) (hk : (B.pending a.1).InternalAt a.2 k)
    {z v : Copy P X} (touch : (R.primitive k a).touches z) :
    (∃ t, (R.primitive k a).dom t ∧ (R.primitive k a).Adj t z v) ↔
      (L k.val).Primitive z v ∧ (L k.val).pathOnly z.1 ∧ (L k.val).pathOnly v.1 := by
  let s := idx (B:=B) k (.inl a) false
  let c := R.chart k (.inl a) false
  constructor
  · rintro ⟨t,ht,adj⟩
    have old : ((L k.val).rows s).dom (c.toOld t) := c.inside t ht
    have res := (R.primitive_dom k hk t).mp ht
    have path : ((L k.val).rows s).cyclic = false :=
      (((B.batch a).closed false t res).1.2 k false).1
    refine ⟨⟨s,c.toOld t,old,adj⟩,?_⟩
    have owner (i : Nat) (hi : i ≤ (R.primitive k a).d) :
        (L k.val).pathOnly (((R.primitive k a).entry t i).1) := by
      intro b j u row
      have src : (L k.val).rowAt s i (c.toOld t) (((R.primitive k a).entry t i).1) :=
        ⟨hi,old,rfl⟩
      rw [((L k.val).row_unique row src).1]
      exact path
    obtain ⟨i,hi,e⟩ := adj
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨owner i (Nat.le_of_lt hi),owner (i+1) hi⟩
    · exact ⟨owner (i+1) hi,owner i (Nat.le_of_lt hi)⟩
  · rintro ⟨edge,_,_⟩
    obtain ⟨i,t,hi,ht,e⟩ := touch
    have src : (L k.val).rowAt s i (c.toOld t) z.1 := ⟨hi,c.inside t ht,e⟩
    exact ⟨t,ht,(L k.val).adj_of_source src edge⟩

end Plan.Round
end MISR.Walk.Overlay
