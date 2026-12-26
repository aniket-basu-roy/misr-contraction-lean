module
public import LocalBatch

/-! # Producing the batches from the geometric atom construction

An atom without an internal conflict contributes just its cell. For a
returning atom we reserve both physical tips over every coordinate of U.
The pieces are the complete surviving fringe restrictions, including
unlisted parameters. The characterization by the common cut applies only
to listed pairs.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Batch
variable {X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate}
    {H : Pending X m L} {s : Signature m N}

def covers (B : Batch H s) (t : X) := ∃ G ∈ B.pieces, G.pair.dom t

def plain (h : ¬ H.Internal s) : Batch H s where
  reserve _ _ := False
  closed _ _ u := u.elim
  pieces := [H.clip (H.cell s) (H.cell_convex s) (fun _ e => e)]
  nodup := by simp
  origin := by
    intro G hG t
    obtain rfl := List.mem_singleton.mp hG
    exact fun ht => ⟨ht, fun _ => ⟨rfl,id⟩⟩
  unique := by
    intro G hG D hD _ _ _
    exact (List.mem_singleton.mp hG).trans (List.mem_singleton.mp hD).symm
  clear := by
    intro G hG s'
    obtain rfl := List.mem_singleton.mp hG
    rintro ⟨j,k,u,b,r,q,x,y,path,dom,hx,hy,ex,ey⟩
    exact h ⟨j,k,u,b,r,q,x,y,path,dom,hx.1,hy.1,ex,ey⟩

theorem plain_reserve (h : ¬ H.Internal s) (r : Bool) (t : X) :
    ¬ (plain h).reserve r t := id

theorem plain_covers (h : ¬ H.Internal s) (t : X) :
    (plain h).covers t ↔ H.cell s t := by
  constructor
  · rintro ⟨G,hG,ht⟩
    exact ((plain h).origin G hG _ ht).1
  · exact fun ht => ⟨_,List.mem_cons_self,ht⟩

end MISR.Walk.Overlay.Batch

namespace MISR.Walk.Marked.Charts
open Overlay Lean.Grind
variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X]
    {P : Type} {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    {j : Fin m} (A : Charts H s j) (c : Complete X)
    (actual : List {t // H.cell s t}) (res : Fin m)

noncomputable def batch : Batch H s where
  reserve r t := ∃ ht : H.cell s t, A.U c actual res (H.coordinate j r t ht)
  closed := by
    rintro r t ⟨ht,inside⟩
    let x := H.coordinate j r t ht
    have overlap := A.U_subset c actual res inside
    let R := A.conflict
    have recv : R.addr r x = t := R.addr_of_coordinate r ht
    have off : legAt (s j false).2 (!r) = !(legAt (s j false).2 r) := by
      cases r <;> simp [legAt]
    refine ⟨ht,j,x,legAt (s j false).2 r,(s j false).1,R.addr (!r) x,
      ⟨R.inside overlap (!r),?_⟩,R.inside overlap (!r),(ht.2 j false).1,
      Pending.InternalAt.live overlap,?_,?_⟩
    · rw [R.recover overlap (!r)]
      exact inside
    · exact (R.agree overlap r).symm.trans (congrArg (H.pair.tip r) recv)
    · rw [← off]
      exact (R.agree overlap (!r)).symm
  pieces := Classical.choose (A.retained_fringe c actual res)
  nodup := (Classical.choose_spec (A.retained_fringe c actual res)).1
  origin := by
    intro G hG t ht
    have ok := (Classical.choose_spec (A.retained_fringe c actual res)).2.2.1 G hG
    obtain ⟨h,fr⟩ := ok.2.2.2.1 t ht
    refine ⟨h,fun r => ⟨ok.2.2.1 r t,?_⟩⟩
    rintro ⟨_,inside⟩
    cases r
    · exact fr.2.1 inside
    · exact fr.2.2.1 inside
  unique := (Classical.choose_spec (A.retained_fringe c actual res)).2.2.2.1
  clear := fun G hG =>
    ((Classical.choose_spec (A.retained_fringe c actual res)).2.2.1 G hG).2.2.2.2.2

theorem batch_reserve (r : Bool) {t : X} (ht : H.cell s t) :
    (A.batch c actual res).reserve r t ↔ A.U c actual res (H.coordinate j r t ht) :=
  ⟨fun ⟨_,u⟩ => u, fun u => ⟨ht,u⟩⟩

theorem batch_length : (A.batch c actual res).pieces.length ≤ 2*m+4 :=
  (Classical.choose_spec (A.retained_fringe c actual res)).2.1

theorem batch_covers {t : {t // H.cell s t}} (ht : t ∈ actual) :
    let x := H.coordinate j false t.val t.property
    let y := H.coordinate j true t.val t.property
    (A.batch c actual res).covers t.val ↔
      ¬ A.U c actual res x ∧ ¬ A.U c actual res y ∧ ¬ A.Cut c actual res x y :=
  (Classical.choose_spec (A.retained_fringe c actual res)).2.2.2.2 t ht

/-- An uncharged actual pair belongs to a whole selected block or
to a retained fringe piece. The alternatives are mutually exclusive. -/
theorem batch_partition {t : {t // H.cell s t}} (ht : t ∈ actual) :
    let x := H.coordinate j false t.val t.property
    let y := H.coordinate j true t.val t.property
    let inside := A.Joint c actual res x y
    let kept := (A.batch c actual res).covers t.val
    (¬ A.Cut c actual res x y ↔ inside ∨ kept) ∧ ¬ (inside ∧ kept) := by
  intro x y inside kept
  have i : inside ↔ A.Touches c actual res x y ∧ ¬ A.Cut c actual res x y :=
    A.joint_iff c actual res ht
  have k : kept ↔ ¬ A.U c actual res x ∧ ¬ A.U c actual res y ∧ ¬ A.Cut c actual res x y :=
    A.batch_covers c actual res ht
  rw [i,k]
  unfold Touches
  exact ⟨⟨fun h => by
    by_cases a : A.U c actual res x
    · exact Or.inl ⟨Or.inl a,h⟩
    by_cases b : A.U c actual res y
    · exact Or.inl ⟨Or.inr b,h⟩
    exact Or.inr ⟨a,b,h⟩,
    fun h => h.elim And.right (fun g => g.2.2)⟩,
    fun h => h.1.1.elim h.2.1 h.2.2.1⟩

end MISR.Walk.Marked.Charts
