module
public import EndTrace

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}

open EndFiber EndMissing
variable [LE X] [LT X] {N m i : Nat} {mate next : Copy P X → Option (Copy P X)}
    {T : Transfer P X} {V : X → Prop} {R : ReturnMap X}
    {S : Strip X P X} {G : Layer X P X N mate} {s : Fin N}

/-- A direct geometric specification, independent of word tables. -/
def EndEdge (T : Transfer P X) (D : Book m i S) (V : X → Prop) (z w : Copy P X) :=
  TraceEdge T S V z w ∨ T.image (fun e => D.turn e ∧ D.Arc V e) (z,w)

structure EndSpec (T : Transfer P X) (D : Book m i S) (V : X → Prop)
    (A : Component next) : Prop where
  bound : A.size ≤ 5
  paths : ∀ j, (A.layer.rows j).cyclic = false
  covers : ∀ v, A.layer.covered v ↔ EndVertex T S V v
  edges : ∀ z w, A.layer.Primitive z w ↔ EndEdge T D V z w

theorem EndEdge.image {D : Book m i S} {z w : Copy P X} (e : EndEdge T D V z w)
    (inside : ∀ x, V x → S.dom x) : T.image (D.Arc V) (z,w) := by
  rcases e with h|⟨a,g,f⟩
  · obtain ⟨a,g,f⟩ := h.image inside
    exact ⟨a,.inl g,f⟩
  · exact ⟨a,g.2,f⟩

variable {D : Book m i (G.rows s)} (graph : D.Graph R false)

include graph in
theorem oneEnd (F : EndMissing.Data T (G.rows s) V next) {p : Bool}
    (yes : Present T (G.rows s) V p) (no : Absent T (G.rows s) V (!p)) :
    EndSpec T D V (Component.singleton (F.layer G s yes)) := by
  refine ⟨by exact (by decide : 1 ≤ 5),fun _ => rfl,F.covered_iff G s yes no,?_⟩
  intro z w
  exact ((F.traces G s yes no).exact_edges z w).trans
    (or_iff_left (no_return graph no (z,w))).symm

include graph in
theorem noEnds (dead : ∀ r, Absent T (G.rows s) V r) :
    EndSpec T D V (Component.singleton (Component.join (next:=next) [] .nil)) := by
  refine ⟨Nat.zero_le _,fun j => Fin.elim0 j,?_,?_⟩
  · intro v
    constructor
    · rintro ⟨j,_⟩; exact Fin.elim0 j
    · rintro ⟨r,x,j,_,hx,_,re,_⟩
      exact False.elim (blocked (dead r) hx j re)
  · intro z w
    constructor
    · rintro ⟨j,_⟩; exact Fin.elim0 j
    · rintro (⟨r,x,j,hx,_,re,_⟩|turn)
      · exact False.elim (blocked (dead r) hx (j+1) re)
      · exact False.elim (no_return graph (dead false) _ turn)

variable [Std.IsLinearOrder X] (matched : ∀ e, D.turn e → mate e.1 = some e.2)
    (carry : CarriedMate T mate next)

theorem bothEnds (F : EndFiber.Data T (G.rows s) V next) :
    EndSpec T D V (Component.singleton (F.splice G s D graph matched carry).layer) := by
  let H := F.splice G s D graph matched carry
  refine ⟨Nat.le_refl 5,H.all_paths,fun v => (H.covered v).trans (F.covered_iff G s v),?_⟩
  intro z w
  exact (F.physical_edges G s D graph matched carry z w).trans
    (or_congr ((F.traces G s).exact_edges z w) Iff.rfl)

include graph matched carry in
/-- Dispatch only on the two tip bits. All three branches specify
the same vertex and edge predicates. -/
theorem assemble_ends (F : EndMissing.Data T (G.rows s) V next)
    (broken : Broken T.send (G.rows s) V) :
    ∃ A : Component next, EndSpec T D V A := by
  rcases F.tips false with l|l <;> rcases F.tips true with r|r
  · have all : ∀ b, Present T (G.rows s) V b := by intro b; cases b; exact l; exact r
    let both : EndFiber.Data T (G.rows s) V next :=
      ⟨F.convex,F.inside,F.status,broken,all,F.geometry,F.links⟩
    exact ⟨_,bothEnds graph matched carry both⟩
  · exact ⟨_,oneEnd graph F l r⟩
  · exact ⟨_,oneEnd graph F r l⟩
  · exact ⟨_,noEnds graph (by intro b; cases b; exact l; exact r)⟩

end MISR.Walk.Overlay.Cyclic

