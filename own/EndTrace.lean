module
public import EndPhysical
public import EndMissingLocated

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}

open EndFiber EndMissing
variable [LE X] {S : Strip X P X} {V : X → Prop} {T : Transfer P X}
    {next : Copy P X → Option (Copy P X)} {n : Nat}

/-- Trace edge on the inward path from either old tip. Reaching i+1
ensures the exit switch at i survives in the same vertex. -/
def TraceEdge (T : Transfer P X) (S : Strip X P X) (V : X → Prop) (z w : Copy P X) :=
  ∃ r x i, V x ∧ i < S.d ∧ reaches T S r x (i+1) ∧
    Unordered z w (flip (T.port (S.orientedEntry r x i)))
      (T.port (S.orientedEntry r x (i+1)))

/-- Description of the inward paths before the return is added. -/
structure Traces (T : Transfer P X) (S : Strip X P X) (V : X → Prop)
    (U : Layer X P X n next) where
  dir : Fin n → Bool
  all : ∀ r, Absent T S V r ∨ ∃ j, dir j = r
  dom : ∀ j, (U.rows j).dom = V
  bound : ∀ j, (U.rows j).d ≤ S.d
  reach : ∀ j x, V x → ∀ i, i ≤ S.d → (reaches T S (dir j) x i ↔ i ≤ (U.rows j).d)
  port : ∀ j x, V x → ∀ i, i ≤ (U.rows j).d →
    T.send (S.orientedEntry (dir j) x i) = some ((U.rows j).entry x i)

namespace Traces
variable {U : Layer X P X n next} (H : Traces T S V U)

theorem read (j : Fin n) {x : X} (hx : V x) {i : Nat} (hi : i ≤ (U.rows j).d) :
    T.port (S.orientedEntry (H.dir j) x i) = (U.rows j).entry x i := by
  rw [Transfer.port,H.port j x hx i hi]; rfl

include H in
theorem exact_edges (z w : Copy P X) : U.Primitive z w ↔ TraceEdge T S V z w := by
  constructor
  · rintro ⟨j,x,hx,i,hi,adj⟩
    rw [H.dom] at hx
    have l := Nat.lt_of_lt_of_le hi (H.bound j)
    refine ⟨H.dir j,x,i,hx,l,(H.reach j x hx _ l).mpr hi,?_⟩
    rw [H.read j hx (Nat.le_of_lt hi),H.read j hx (i:=i+1) hi]
    exact adj
  · rintro ⟨r,x,i,hx,hi,reach,adj⟩
    rcases H.all r with miss|⟨j,rfl⟩
    · exact False.elim (blocked miss hx _ reach)
    have h : i < (U.rows j).d := (H.reach j x hx _ hi).mp reach
    rw [H.read j hx (Nat.le_of_lt h),H.read j hx (i:=i+1) h] at adj
    exact ⟨j,x,(H.dom j).symm ▸ hx,i,h,adj⟩

end Traces

variable {N : Nat} {mate : Copy P X → Option (Copy P X)}
    (G : Layer X P X N mate) (s : Fin N)

def EndFiber.Data.traces (F : EndFiber.Data T (G.rows s) V next) :
    Traces T (G.rows s) V (F.layer G s) where
  dir := side
  all r := .inr ⟨slot r,side_slot r⟩
  dom _ := rfl
  bound j := F.depth_le (side j)
  reach j _ h _ hi := F.reaches_iff (side j) h hi
  port j _ h _ hi := F.arrive (side j) h hi

def EndMissing.Data.traces (F : EndMissing.Data T (G.rows s) V next)
    {p : Bool} (yes : Present T (G.rows s) V p) (no : Absent T (G.rows s) V (!p)) :
    Traces T (G.rows s) V (F.layer G s yes) where
  dir _ := p
  all r := by
    by_cases eq : p = r
    · exact .inr ⟨0,eq⟩
    have ne : (!p) = r := by cases p <;> cases r <;> simp_all
    exact .inl (ne ▸ no)
  dom _ := rfl
  bound _ := EndMissing.Data.depth_le yes
  reach _ _ h _ hi := F.reach yes h hi
  port _ _ h _ hi := F.arrive yes h hi

theorem TraceEdge.image {z w : Copy P X} (h : TraceEdge T S V z w)
    (inside : ∀ x, V x → S.dom x) : T.image (InRow S V) (z,w) := by
  obtain ⟨r,x,j,v,lt,reach,u⟩ := h
  have linked := reach.2 j (Nat.lt_succ_self _)
  have fst := T.port_eq linked.flip_imp
  rw [← T.port_flip linked] at fst
  have snd : T.send (S.orientedEntry r x (j+1)) = some (T.port (S.orientedEntry r x (j+1))) := by
    have q := reach.1
    unfold Transfer.port
    cases e : T.send (S.orientedEntry r x (j+1)) <;> simp_all only [Option.isSome_none,
      Bool.false_eq_true,Option.getD_some]
  rcases u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨(_, _),⟨x,v,inside _ v,(S.orAdj_iff r x _ _).mp ⟨j,lt,.inl ⟨rfl,rfl⟩⟩⟩,fst,snd⟩
  · exact ⟨(_, _),⟨x,v,inside _ v,(S.orAdj_iff r x _ _).mp ⟨j,lt,.inr ⟨rfl,rfl⟩⟩⟩,snd,fst⟩

end MISR.Walk.Overlay.Cyclic

