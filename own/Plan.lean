module
public import LocalBatch
public import OldPath

/-! # Original atoms and surviving restrictions -/
@[expose] public section
namespace MISR.Walk.Overlay

structure Plan (J X : Type) [LE X] {P : Type} (m : Nat) {N : Nat}
    {mate : Copy P X → Option (Copy P X)} (L : Nat → Layer X P X N mate) where
  pending : J → Pending X m L
  matching : ∀ a b r s x y, (pending a).pair.dom x → (pending b).pair.dom y →
    (pending a).pair.tip r x = (pending b).pair.tip s y → a = b ∧ r = s
  batch : ∀ a : J × Signature m N, Batch (pending a.1) a.2

namespace Plan
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}

abbrev Label (J : Type) (m N : Nat) := J × Signature m N

structure Atom (B : Plan J X m L) where
  parent : Label J m N
  active : parent.2 ∈ (B.pending parent.1).atoms
  piece : Pending X m L
  mem : piece ∈ (B.batch parent).pieces

structure Point (B : Plan J X m L) where
  atom : B.Atom
  t : X
  live : atom.piece.pair.dom t

def Point.tip (p : B.Point) (r : Bool) := p.atom.piece.pair.tip r p.t

theorem population (B : Plan J X m L) (inputs : List J) (all : ∀ i, i ∈ inputs) :
    ∃ l : List B.Atom, l.Nodup ∧ ∀ a, a ∈ l := by
  let raw : List B.Atom := inputs.flatMap fun i =>
    (B.pending i).atoms.attach.flatMap fun s =>
      (B.batch (i,s.val)).pieces.attach.map fun g => ⟨(i,s.val),s.property,g.val,g.property⟩
  obtain ⟨l,nd,_,ok⟩ := Marked.trim raw
  refine ⟨l,nd,?_⟩
  rintro ⟨⟨i,s⟩,hs,g,hg⟩
  exact (ok _).mpr (List.mem_flatMap.mpr ⟨i,all i,
    List.mem_flatMap.mpr ⟨⟨s,hs⟩,List.mem_attach _ _,
      List.mem_map.mpr ⟨⟨g,hg⟩,List.mem_attach _ _,rfl⟩⟩⟩)

variable {a b : Label J m N} {r q : Bool} {x y : X} {z w : Copy P X}

theorem identify (B : Plan J X m L)
    (hx : (B.pending a.1).cell a.2 x) (hy : (B.pending b.1).cell b.2 y)
    (h : (B.pending a.1).pair.tip r x = (B.pending b.1).pair.tip q y) :
    a = b ∧ r = q ∧ x = y := by
  obtain ⟨i,s⟩ := a
  obtain ⟨k,d⟩ := b
  obtain ⟨e,f⟩ := B.matching i k r q x y hx.1 hy.1 h
  subst k q
  have g := (B.pending i).pair.inject r x y hx.1 hy.1
    (congrArg (fun t : Copy P X => t.1.2) h)
  subst y
  have eq : s = d := (B.pending i).cell_unique hx hy
  subst d
  exact ⟨rfl,rfl,rfl⟩

theorem Point.origin (p : B.Point) :
    (B.pending p.atom.parent.1).cell p.atom.parent.2 p.t ∧
    ∀ r, p.tip r = (B.pending p.atom.parent.1).pair.tip r p.t ∧
      ¬ (B.batch p.atom.parent).reserve r p.t :=
  (B.batch _).origin _ p.atom.mem _ p.live

theorem Point.free (p : B.Point) (r : Bool) : mate (p.tip r) = none :=
  p.atom.piece.free _ p.live r

theorem Point.incident (p : B.Point) (k : Fin m) (r : Bool) :
    (L k.val).terminalAt (p.atom.parent.2 k r) (p.tip r) := by
  rw [(p.origin.2 r).1]
  exact p.origin.1.2 k r

theorem Point.cell (p : B.Point) : p.atom.piece.cell p.atom.parent.2 p.t :=
  ⟨p.live,p.incident⟩

/-- This includes different restrictions of the same original atom. -/
theorem Point.unique {p d : B.Point} (eq : p.tip r = d.tip q) : p = d ∧ r = q := by
  obtain ⟨same,legs,par⟩ := B.identify (a:=p.atom.parent) (b:=d.atom.parent)
    p.origin.1 d.origin.1 (((p.origin.2 r).1.symm.trans eq).trans (d.origin.2 q).1)
  refine ⟨?_,legs⟩
  obtain ⟨⟨a,ha,g,hg⟩,x,hx⟩ := p
  obtain ⟨⟨b,hb,f,hf⟩,y,hy⟩ := d
  change a = b at same
  change x = y at par
  subst b y
  have h := (B.batch a).unique g hg f hf x hx hy
  subst f
  rfl

theorem Point.different {p d : B.Point} {k : Fin m}
    (h : (L k.val).Across (p.tip r) (d.tip q)) : p.atom ≠ d.atom := by
  intro same
  obtain ⟨g,x,hx⟩ := p
  obtain ⟨f,y,hy⟩ := d
  change g = f at same
  subst f
  obtain ⟨v,u,b,hv,hu,s,t⟩ := h
  exact (B.batch g.parent).clear g.piece g.mem g.parent.2
    ⟨k,v,u,b,r,q,x,y,hv,hu,(Point.cell (B:=B) ⟨g,x,hx⟩),
      (Point.cell (B:=B) ⟨g,y,hy⟩),s,t⟩

/-- Reservation uses one leg at a time, regardless of the pending partner. -/
def Reserved (B : Plan J X m L) (a : Label J m N) (z : Copy P X) :=
  ∃ r x, (B.batch a).reserve r x ∧ (B.pending a.1).pair.tip r x = z

theorem Reserved.free (h : B.Reserved a z) : mate z = none := by
  obtain ⟨r,x,hx,rfl⟩ := h
  exact (B.pending a.1).free _ ((B.batch a).closed _ _ hx).1.1 r

theorem Reserved.incident (h : B.Reserved a z) (k : Fin m) :
    ∃ l, (L k.val).terminalAt l z := by
  obtain ⟨r,x,hx,rfl⟩ := h
  exact ⟨_,((B.batch a).closed _ _ hx).1.2 k r⟩

theorem Reserved.partner (h : B.Reserved a z) :
    ∃ (k : Fin m) (w : Copy P X), B.Reserved a w ∧ (L k.val).Across z w := by
  obtain ⟨r,x,hx,rfl⟩ := h
  obtain ⟨_,k,u,b,v,y,hy,_,hv,hu,ex,ey⟩ := (B.batch a).closed _ _ hx
  exact ⟨k,_,⟨!r,y,hy,rfl⟩,v,u,b,hv,hu,ex,ey⟩

theorem Reserved.unique (h : B.Reserved a z) (g : B.Reserved b z) : a = b := by
  obtain ⟨r,x,hx,rfl⟩ := h
  obtain ⟨q,y,hy,e⟩ := g
  exact (B.identify (a:=a) (b:=b) ((B.batch a).closed _ _ hx).1
    ((B.batch b).closed _ _ hy).1 e.symm).1

theorem Point.outside (p : B.Point) (r : Bool) (a : Label J m N) :
    ¬ B.Reserved a (p.tip r) := by
  rintro ⟨q,y,g,e⟩
  obtain ⟨f,t,u⟩ := B.identify (a:=a) (b:=p.atom.parent)
    ((B.batch a).closed _ _ g).1 p.origin.1 (e.trans (p.origin.2 r).1)
  subst a q y
  exact (p.origin.2 r).2 g

/-- Across every version a globally free terminal on the path of a
reserved tip is another reservation of the same owner. -/
theorem Reserved.saturate {k : Fin m} {l : Slot N} (h : B.Reserved a z)
    (free : mate w = none) (endp : (L k.val).terminalAt l w)
    (same : (L k.val).Together z w) : B.Reserved a w := by
  obtain ⟨_,left⟩ := h.incident k
  rcases (Layer.Together.iff_ends left endp).mp same with e|ac
  · exact e ▸ h
  obtain ⟨_,_,g,p⟩ := h.partner
  exact p.unique ac g.free free ▸ g

end Plan
end MISR.Walk.Overlay
