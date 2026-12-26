module
public import CyclicCrop

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}
variable [LE X] [LT X] {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {G : Layer X P X N mate} {s : Fin N} {i : Nat}

namespace Book
variable {S : Strip X P X} (D : Book m i S) (E : Events D.K X) (T : Transfer P X)

theorem mark_opens (Q : Run D.system) {k : Nat} (valid : k < (D.system.family Q.b).size)
    (who : (D.system.family Q.b).atIdx k = i)
    (permit : Q.permits i)
    (mark : D.marked E Q.b k (zone (D.system.family Q.b).size k Q.lo)) :
    D.opening E Q := by
  obtain ⟨l,hl,p,ne,z⟩ := permit
  obtain rfl := (D.system.family Q.b).distinct l k hl valid (p.trans who.symm)
  refine ⟨_,hl,p,ne,?_,mark⟩
  intro j lo hi
  exact Nat.le_antisymm (Nat.le_trans (zone_mono _ _ hi) (Nat.le_of_eq z.symm))
    (zone_mono _ _ lo)

theorem endpoint_opens (Q : Run D.system) {k d : Nat}
    (valid : k < (D.system.family Q.b).size) (who : (D.system.family Q.b).atIdx k = i)
    (permit : Q.permits i)
    (lo : 0 < d) (hi : d < D.system.width Q.b)
    (cut : d % (D.system.family Q.b).size = k)
    (event : (D.system.grid Q.b).z d ∈ E.moving Q.b)
    (near : (Q.lo ≤ d-1 ∧ d-1 ≤ Q.hi) ∨ (Q.lo ≤ d ∧ d ≤ Q.hi)) :
    D.opening E Q := by
  obtain ⟨left,right,_⟩ := D.event_cut E Q.b k d lo hi cut event (fun _ => True)
  apply D.mark_opens E Q valid who permit
  obtain ⟨l,hl,p,_,z⟩ := permit
  have e := (D.system.family Q.b).distinct l k hl valid (p.trans who.symm)
  subst l
  have same (j : Nat) (h : Q.lo ≤ j ∧ j ≤ Q.hi) :
      zone (D.system.family Q.b).size k Q.lo = zone (D.system.family Q.b).size k j :=
    Nat.le_antisymm (zone_mono _ _ h.1) (Nat.le_trans (zone_mono _ _ h.2) (Nat.le_of_eq z.symm))
  rcases near with h|h
  · rwa [same _ h]
  · rwa [same _ h]

/-- Exact retention on an opened list uses only ports of the requested
factor. Outer fragments and unused end copies may be missing. -/
theorem scan_iff (Q : Run D.system) {w : Word (Copy P X)} :
    Scanned T Q.path w ↔ Switches flip w ∧ ∃ u, Q.contains u ∧ Carries T.send u w := by
  rw [scanned_iff]
  exact ⟨fun h => ⟨h.1,h.factor⟩,fun ⟨sw,_,sub,c⟩ => along_of_factor sw sub c⟩

theorem opened_factor (Q : Run D.system) (op : D.opening E Q)
    {v w : Word (Copy P X)} (sub : Q.contains v)
    (c : Carries T.send v w) (sw : Switches flip w) : D.emitted E T w :=
  .inl ⟨Q,op,(D.scan_iff T Q).mpr ⟨sw,v,sub,c⟩⟩

/-- A fixed return is never lost by subdividing its ordinary piece at
a singleton. Only the two ports of the link itself have to arrive. -/
theorem fixed_survives [Std.IsLinearOrder X] {x : X} {r : Bool} {f : Edge P X}
    (hx : S.dom x) (ordinary : ¬ D.openedAt E x)
    (turn : D.turn (S.tip r x,S.tip (!r) x))
    (sent : Sent T.send (S.tip r x,S.tip (!r) x) f) : D.emitted E T [f] := by
  obtain ⟨a,mem⟩ := (D.piece_cover E T).mpr ⟨hx,ordinary⟩
  apply D.send_single E T a _ sent
  refine .inr ⟨turn,?_⟩
  intro z h
  rcases h with rfl|rfl
  · exact ⟨_,r,mem,hx,rfl⟩
  · exact ⟨_,!r,mem,hx,rfl⟩

end Book

end MISR.Walk.Overlay.Cyclic

