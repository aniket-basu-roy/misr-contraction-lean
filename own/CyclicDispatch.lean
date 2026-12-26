module
public import CyclicKeep
public import CyclicPathSplit
public import CyclicOrigin

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}
variable [LE X] [LT X] {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {G : Layer X P X N mate} {s : Fin N} {i : Nat}

/-- The inputs to the walk part of transfer. Moving events are expressed
in the common witness grid. Ordinary cuts are in the primitive parameter.
An optional common refinement can isolate a change of chart. -/
structure Events (K X : Type) where
  moving : K → List X
  ordinary : List X
  group : X → Option X := fun _ => none

def Events.side (E : Events K X) (a x : X) :=
  E.group a = E.group x ∧ ∀ y ∈ E.ordinary, (a < y ↔ x < y) ∧ (y < a ↔ y < x)

theorem Events.isolate [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    (E : Events K X) (a : X) (ha : a ∈ E.ordinary) (x : X) :
    E.side a x ↔ x = a := by
  constructor
  · intro h
    obtain ⟨l,r⟩ := h.2 a ha
    apply Std.le_antisymm
    · exact Std.not_lt.mp (fun f => Std.lt_irrefl (r.mpr f))
    · exact Std.not_lt.mp (fun f => Std.lt_irrefl (l.mpr f))
  · rintro rfl
    exact ⟨rfl,fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩

namespace Book
variable {S : Strip X P X} (D : Book m i S) (E : Events D.K X)

def marked (b : D.K) (k a : Nat) :=
  ∃ x ∈ E.moving b, (D.system.grid b).marks (D.system.width b)
    (D.system.family b).size k a x

/-- The closure test is on the zone. The point itself must satisfy Own. -/
def openedAt (t : X) :=
  ∃ b k j x r q, k < (D.system.family b).size ∧ (D.system.family b).atIdx k = i ∧
    k ≠ D.system.omitted b ∧ j < D.system.width b ∧ (D.system.grid b).Own j x ∧
    D.marked E b k (zone (D.system.family b).size k j) ∧
    S.tip r t = D.system.pin b q x

/-- Open at events before processing the uniform components. -/
def opening (Q : Run D.system) :=
  ∃ k, k < (D.system.family Q.b).size ∧ (D.system.family Q.b).atIdx k = i ∧
    k ≠ D.system.omitted Q.b ∧
    (∀ d, Q.lo ≤ d → d ≤ Q.hi →
      zone (D.system.family Q.b).size k d = zone (D.system.family Q.b).size k Q.lo) ∧
    D.marked E Q.b k (zone (D.system.family Q.b).size k Q.lo)

theorem opening_permits {Q : Run D.system} (h : D.opening E Q) : Q.permits i := by
  obtain ⟨k,hk,eq,ne,same,_⟩ := h
  exact ⟨k,hk,eq,ne,(same Q.hi Q.order (Nat.le_refl _)).symm⟩

theorem opening_cells {Q : Run D.system} (h : D.opening E Q)
    (j : Nat) (hj : j ≤ Q.n) {r q : Bool} {t : X}
    (tip : S.tip r t = D.system.pin Q.b q (Q.point j)) : D.openedAt E t := by
  obtain ⟨k,hk,eq,ne,same,mark⟩ := h
  exact ⟨Q.b,k,Q.cell j,Q.point j,r,q,hk,eq,ne,Q.valid hj,Q.owned j,by
    rw [same _ (Q.bounds hj).1 (Q.bounds hj).2]; exact mark,tip⟩

theorem event_cut (b : D.K) (k j : Nat) (lo : 0 < j) (hi : j < D.system.width b)
    (cut : j % (D.system.family b).size = k)
    (event : (D.system.grid b).z j ∈ E.moving b) (V : X → Prop) :
    let p := (D.system.family b).size
    let G := D.system.grid b
    let n := D.system.width b
    D.marked E b k (zone p k (j-1)) ∧ D.marked E b k (zone p k j) ∧
    ¬ G.keeps V n p k (zone p k (j-1)) (G.z j) ∧
    (G.keeps V n p k (zone p k j) (G.z j) ↔ V (G.z j)) := by
  intro p G n
  obtain ⟨_,marks,keeps,ne⟩ := G.mark_cut lo hi cut V
  exact ⟨⟨_,event,(marks _).mpr (.inl rfl)⟩,⟨_,event,(marks _).mpr (.inr rfl)⟩,
    ne,(keeps _).trans (and_iff_right rfl)⟩

variable (T : Transfer P X)

def piece (a : X) : X → Prop :=
  statusCell T.send S (fun t => ¬ D.openedAt E t ∧ E.side a t) a

variable [Std.IsLinearOrder X]

theorem piece_cover {x : X} : (∃ a, D.piece E T a x) ↔ S.dom x ∧ ¬ D.openedAt E x := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨statusCell.point h |>.2.1,(statusCell.point h).1.1⟩
  · rintro ⟨d,n⟩
    exact ⟨x,statusCell.self_iff.mpr ⟨⟨n,rfl,fun _ _ => ⟨Iff.rfl,Iff.rfl⟩⟩,d⟩⟩

theorem piece_same {a b x : X} (p : D.piece E T a x) (q : D.piece E T b x) :
    D.piece E T a = D.piece E T b := by
  have ax := (statusCell.point p).1.2
  have bx := (statusCell.point q).1.2
  have base : (fun t => ¬ D.openedAt E t ∧ E.side b t) =
      (fun t => ¬ D.openedAt E t ∧ E.side a t) := by
    funext t
    apply propext
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨g,h⟩
      exact ⟨ax.1.trans (bx.1.symm.trans g),fun y f =>
        ⟨(ax.2 y f).1.trans ((bx.2 y f).1.symm.trans (h y f).1),
         (ax.2 y f).2.trans ((bx.2 y f).2.symm.trans (h y f).2)⟩⟩
    · rintro ⟨g,h⟩
      exact ⟨bx.1.trans (ax.1.symm.trans g),fun y f =>
        ⟨(bx.2 y f).1.trans ((ax.2 y f).1.symm.trans (h y f).1),
         (bx.2 y f).2.trans ((ax.2 y f).2.symm.trans (h y f).2)⟩⟩
  unfold piece at p q ⊢
  rw [base] at q ⊢
  exact statusCell.same p q

theorem piece_uniform (a : X) :
    Intact T.send S (D.piece E T a) ∨ Broken T.send S (D.piece E T a) :=
  statusCell.dichotomy _ _ _ _

end Book

end MISR.Walk.Overlay.Cyclic

