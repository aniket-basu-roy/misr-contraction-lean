module
public import CyclicIndex

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}
variable [LE X] [LT X] {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {G : Layer X P X N mate} {s : Fin N} {i : Nat}

def Factor {C : Type} (w u : Word C) := ∃ x y, u = x ++ (w ++ y)

namespace Book
variable {S : Strip X P X} (D : Book m i S) (T : Transfer P X)

/-- Destination switches and actual images of the restricted graph.
Only the long branch uses the mapped expanded list and mapped phase test.
The unrestricted one-jump branch includes crossings between old phases. -/
def keep (V : X → Prop) (w : Word (Copy P X)) :=
  T.walk (D.Arc V) w ∧ (hits (T.painted D.F) w ≤ 1 ∨
    ∃ Q : Run D.system, 0 < Q.n ∧ D.inside V Q ∧ D.samePhase T Q ∧
      Factor w (T.push Q.path))

variable {V : X → Prop} {w u : Word (Copy P X)}

theorem read_multi (intact : Intact T.send S V) (h : D.keep T V w)
    (many : 2 ≤ hits (T.painted D.F) w) :
    ∃ (Q : Run D.system) (u : Word (Copy P X)), D.inside V Q ∧
      Q.permits i ∧ Q.contains u ∧ Carries T.send u w := by
  obtain ⟨Q,pos,all,phase,sub⟩ := h.2.resolve_left (by omega)
  have whole := T.push_carries (D.inside_live T V Q intact all)
  obtain ⟨u,fac,c⟩ := (clip_path_iff whole w).mpr sub
  exact ⟨Q,u,all,(D.same_iff T V Q intact all pos).mp phase,fac,c⟩

theorem written (intact : Intact T.send S V) (h : D.keep T V w) :
    ∃ u, Carries T.send u w ∧ D.legal u := by
  obtain ⟨u,c,sw,arcs,_⟩ := T.invert h.1
  refine ⟨u,c,sw,fun e he => D.forget (arcs e he),?_⟩
  by_cases small : hits (T.painted D.F) w ≤ 1
  · exact .inl (by rw [c.hits_eq (T.paint D.F)]; exact small)
  obtain ⟨Q,v,_,p,fac,d⟩ := D.read_multi T intact h (by omega)
  rw [c.unique T.inj d]
  exact .inr ⟨Q,p,fac⟩

theorem intact_lift (D : Book m i (G.rows s)) (ok : D.Native G s)
    (intact : Intact T.send (G.rows s) V) (h : D.keep T V w) :
    ∃ u, Carries T.send u w ∧ G.offer u := by
  obtain ⟨u,c,legal⟩ := D.written T intact h
  exact ⟨u,c,D.native_offer ok legal⟩

theorem walk_image (intact : Intact T.send S V) (sw : Switches flip u)
    (arcs : ∀ e ∈ u, D.Arc V e) :
    T.walk (D.Arc V) (T.push u) ∧ Carries T.send u (T.push u) := by
  have live : ∀ e ∈ u, Joined T.send e.1 ∧ Joined T.send e.2 := by
    intro e he
    have r := D.rows (arcs _ he)
    exact ⟨intact.at_row (r _ (.inl rfl)),intact.at_row (r _ (.inr rfl))⟩
  refine ⟨⟨T.push_switches sw (fun e he => (live e he).2),?_⟩,T.push_carries live⟩
  intro f hf
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
  exact ⟨e,arcs e he,T.port_eq (live e he).1,T.port_eq (live e he).2⟩

/-- Every surviving factor of a whole retained phase is permitted.
No switch or offer condition is imposed on the target factor. -/
theorem keep_factor (intact : Intact T.send S V) (Q : Run D.system)
    (inside : D.inside V Q) (permit : Q.permits i) (sub : Q.contains u) :
    D.keep T V (T.push u) := by
  have sw := Q.contains_switches sub
  rw [D.opposite] at sw
  have arcs : ∀ e ∈ u, D.Arc V e := by
    obtain ⟨x,y,eq⟩ := sub
    intro e he
    exact inside e (by rw [eq]; simp [he])
  obtain ⟨walk,c⟩ := D.walk_image T intact sw arcs
  refine ⟨walk,?_⟩
  by_cases small : hits (T.painted D.F) (T.push u) ≤ 1
  · exact .inl small
  rw [← c.hits_eq (T.paint D.F)] at small
  obtain ⟨j,lim,_⟩ := Q.extract sub (by omega)
  have pos : 0 < Q.n := by omega
  refine .inr ⟨Q,pos,inside,(D.same_iff T V Q intact inside pos).mpr permit,?_⟩
  obtain ⟨x,y,eq⟩ := sub
  exact ⟨T.push x,T.push y,by simp only [eq,Transfer.push,List.map_append]⟩

theorem keep_full (intact : Intact T.send S V) (Q : Run D.system)
    (inside : D.inside V Q) (many : 2 ≤ Q.n) :
    D.keep T V (T.push Q.path) ↔ Q.permits i := by
  constructor
  · intro h
    have c := T.push_carries (D.inside_live T V Q intact inside)
    have n := c.hits_eq (T.paint D.F)
    rw [Q.count_path] at n
    obtain ⟨R,u,_,perm,sub,d⟩ := D.read_multi T intact h (by omega)
    rw [d.unique T.inj c] at sub
    exact (Q.offers_full many i).mp ⟨R,perm,sub⟩
  · exact fun p => D.keep_factor T intact Q inside p ⟨[],[],by simp⟩

/-- A version that retains a complete list has exactly the same
permissions on its image. In particular there is no loss at a cut
from choosing a fresh residue order. -/
theorem intact_iff (intact : Intact T.send S (fun _ => True))
    (c : Carries T.send u w) : D.keep T (fun _ => True) w ↔ D.legal u := by
  constructor
  · intro h
    obtain ⟨v,d,l⟩ := D.written T intact h
    rwa [c.unique T.inj d]
  · intro h
    obtain ⟨walk,p⟩ := D.walk_image T intact h.1 (fun e he => D.all_arc (h.2.1 e he))
    rw [target_unique c p]
    rcases h.2.2 with short|⟨Q,perm,fac⟩
    · exact ⟨walk,.inl (by rwa [← p.hits_eq (T.paint D.F)])⟩
    exact D.keep_factor T intact Q (fun e he => D.all_arc (D.motion Q perm e he)) perm fac

theorem intact_numbering (intact : Intact T.send S V) (h : D.keep T V w)
    (many : 2 ≤ hits (T.painted D.F) w) :
    ∃ (Q : Run D.system) (u : Word (Copy P X)) (a : Nat),
      Q.permits i ∧ Q.contains u ∧ Carries T.send u w ∧
      a + hits (T.painted D.F) w ≤ Q.n ∧
      Phase.BoundaryTrace D.F u D.system.label (fun j => Q.cell (a+j)) ∧
      Phase.BoundaryTrace (T.painted D.F) w (D.system.postLabel T.send)
        (fun j => Q.cell (a+j)) ∧
      let lo := min (Q.cell a) (Q.cell (a+hits (T.painted D.F) w)) + 1
      ∀ k, k < (D.system.family Q.b).size →
        D.system.offers ((D.system.family Q.b).atIdx k) u →
        ∀ b, lo ≤ b → b < lo + hits (T.painted D.F) w →
          b % (D.system.family Q.b).size ≠ k := by
  obtain ⟨Q,u,_,p,sub,c⟩ := D.read_multi T intact h many
  rw [← c.hits_eq (T.paint D.F)] at many
  obtain ⟨a,steps⟩ := Q.transferred_numbering T.inj c (T.paint D.F) sub many
  exact ⟨Q,u,a,p,sub,c,steps⟩

end Book

end MISR.Walk.Overlay.Cyclic

