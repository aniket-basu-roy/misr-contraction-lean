module
public import BatchCharts
public import WinFraction

/-! # From the original geometric data to a common population of atoms

Each initial cell either has no internal conflict, or has the return
charts already used to construct the common partition. Empty cells can
always take the first alternative. No saturation, independence or degree
statement is required as input.
-/
@[expose] public section
namespace MISR.Walk.Marked
open Overlay Overlay.Plan Priority Lean.Grind
variable {X J P : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}

inductive Treatment (H : Pending X m L) (s : Signature m N) where
  | plain (h : ¬ H.Internal s)
  | returning (j : Fin m) (A : Charts H s j) (actual : List {t // H.cell s t})

namespace Treatment
variable (D : Treatment H s) (c : Complete X) (res : Fin m)

noncomputable def localBatch : Batch H s := match D with
  | .plain h => Batch.plain h
  | .returning _ A ts => A.batch c ts res

def inside (r : Bool) (t : X) := match D with
  | .plain _ => False
  | .returning j A ts => ∃ h : H.cell s t, A.U c ts res (H.coordinate j r t h)

def actual (t : {t // H.cell s t}) := match D with
  | .plain _ => True
  | .returning _ _ ts => t ∈ ts

def survives (t : {t // H.cell s t}) := match D with
  | .plain _ => True
  | .returning j A ts =>
    let x := H.coordinate j false t.val t.property
    let y := H.coordinate j true t.val t.property
    ¬ A.Touches c ts res x y ∧ ¬ A.Cut c ts res x y

theorem reserve_iff (r : Bool) (t : X) :
    (D.localBatch c res).reserve r t ↔ D.inside c res r t := by
  cases D <;> exact Iff.rfl

theorem covers_iff {t : {t // H.cell s t}} (h : D.actual t) :
    (D.localBatch c res).covers t.val ↔ D.survives c res t := by
  cases D with
  | plain g =>
    exact ⟨fun _ => True.intro,fun _ => (Batch.plain_covers g _).mpr t.property⟩
  | returning j A ts =>
    change (A.batch c ts res).covers _ ↔ _
    have ok := A.batch_covers c ts res (t:=t) h
    dsimp only at ok
    rw [ok]
    simp only [survives,Charts.Touches]
    exact ⟨fun ⟨x,y,z⟩ => ⟨fun a => a.elim x y,z⟩,
      fun ⟨a,b⟩ => ⟨fun e => a (.inl e),fun e => a (.inr e),b⟩⟩

theorem size : (D.localBatch c res).pieces.length ≤ 2*m+4 := by
  cases D with
  | plain _ => change 1 ≤ 2*m+4; omega
  | returning _ A ts => exact A.batch_length c ts res

end Treatment

structure Family (J X : Type) [LE X] [Field X] {P : Type} (m : Nat) {N : Nat}
    {mate : Copy P X → Option (Copy P X)} (L : Nat → Layer X P X N mate) where
  ids : List J
  all : ∀ i, i ∈ ids
  pending : J → Pending X m L
  matching : ∀ a b r s x y, (pending a).pair.dom x → (pending b).pair.dom y →
    (pending a).pair.tip r x = (pending b).pair.tip s y → a = b ∧ r = s
  treatment : ∀ a : Label J m N, Treatment (pending a.1) a.2

namespace Family
variable (F : Family J X m L) (c : Complete X) (res : Fin m)

noncomputable def plan : Plan J X m L :=
  ⟨F.pending,F.matching,fun a => (F.treatment a).localBatch c res⟩

/-- This description of added links is independent of any actual list
membership test. Both coordinates must lie in U, at the same parameter. -/
theorem link_iff (W : Policy J X m N) (k : Fin m) (a : Label J m N) (z w : Copy P X) :
    (F.plan c res).Link W k a z w ↔
      ∃ (r : Bool) (t : X), W k a t ∧ (∀ q, (F.treatment a).inside c res q t) ∧
        (F.pending a.1).pair.tip r t = z ∧ (F.pending a.1).pair.tip (!r) t = w := by
  unfold Plan.Link plan
  simp only [Treatment.reserve_iff]

theorem point_iff (a : Label J m N) {t : {x // (F.pending a.1).cell a.2 x}}
    (h : (F.treatment a).actual t) :
    (∃ p : (F.plan c res).Point, p.atom.parent = a ∧ p.t = t.val) ↔
      (F.treatment a).survives c res t := by
  rw [← (F.treatment a).covers_iff c res h]
  constructor
  · rintro ⟨⟨⟨b,_,G,hG⟩,x,hx⟩,eq,u⟩
    change b = a at eq
    change x = t.val at u
    subst b x
    exact ⟨G,hG,hx⟩
  · rintro ⟨G,g,d⟩
    exact ⟨⟨⟨a,((F.pending a.1).mem_atoms a.2).mpr ⟨_,t.property⟩,G,g⟩,t.val,d⟩,rfl,rfl⟩

theorem point_unique {p q : (F.plan c res).Point}
    (e : p.atom.parent = q.atom.parent) (t : p.t = q.t) : p = q := by
  apply (Plan.Point.unique (r:=false) (q:=false) (p:=p) (d:=q) ?_).1
  rw [(p.origin.2 false).1,(q.origin.2 false).1,e,t]

/-- The old path of each survivor is unchanged. Every interior behaves
as if it were processed alone, and the priority population is the same
for every version and policy. The last line uses rational division. -/
theorem round_result :
    let B := F.plan c res
    ∃ l : List B.Atom, l.Nodup ∧ (∀ a, a ∈ l) ∧ 0 < (orders l).length ∧
      ∀ W : Policy J X m N,
        (∀ k a b x y, B.Support k a x → B.Support k b y → B.Reach W k x y → a = b) ∧
        (∀ k a x y, B.Support k a x → (B.Reach W k x y ↔ B.Reach (Only W a) k x y)) ∧
        (∀ (p : B.Point) r k y, B.Reach W k (p.tip r) y ↔ (L k.val).Together (p.tip r) y) ∧
        (∀ π ∈ orders l, ∀ p d : B.Point, Selected W π p → Selected W π d →
          ∀ k r s, B.Reach W k (p.tip r) (d.tip s) → p = d ∧ r = s) ∧
        (∀ p : B.Point, (rivals l (Rival W p)).length ≤ 2 ∧
          chance W l p = 1 / (((rivals l (Rival W p)).length + 1 : Nat) : Rat) ∧
          (1:Rat) / 3 ≤ chance W l p) := by
  intro B
  obtain ⟨l,nd,full,pos,h⟩ := B.simultaneous_selection F.ids F.all
  refine ⟨l,nd,full,pos,fun W => ⟨?_,?_,?_,(h W).2,?_⟩⟩
  · exact fun _ _ _ _ _ f g e => f.noninterference g e
  · exact fun _ _ _ _ f => f.isolated
  · exact fun p r k y => p.unchanged r k W y
  · exact fun p => ⟨((h W).1 p).1,chance_eq W l nd full p,one_third W l nd full p⟩

end Family
end MISR.Walk.Marked
