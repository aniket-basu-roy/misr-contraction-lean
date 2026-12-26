module
public import RealPLRows
@[expose] public section

/-! Replace arbitrary old parameters by the time of the first row.
No image is enlarged, and all lists and their actual entries agree. -/
namespace MISR.Integration.RealPL
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Marked
open Destination Destination.Native
open scoped Classical

def first (S : Physical) (x : ℝ) := ∃ t, S.dom t ∧ S.level 0 t = x

noncomputable def recover (S : Physical) (x : ℝ) := if h : first S x then h.choose else 0

theorem recover_spec (S : Physical) {x : ℝ} (h : first S x) :
    S.dom (recover S x) ∧ S.level 0 (recover S x) = x := by
  rw [recover,dif_pos h]
  exact h.choose_spec

theorem recover_level (S : Physical) {t : ℝ} (ht : S.dom t) :
    recover S (S.level 0 t) = t := by
  have h := recover_spec S (x:=S.level 0 t) ⟨_,ht,rfl⟩
  exact S.inject _ (Nat.zero_le _) _ _ h.1 ht h.2

noncomputable def rechart (S : Physical) : Strip.Chart S (first S) where
  toOld := recover S
  inside := fun _ h => (recover_spec S h).1
  orient := by
    rcases S.oriented 0 (Nat.zero_le _) with inc|dec
    · left
      intro x y hx hy le
      obtain ⟨a,l⟩ := recover_spec S hx
      obtain ⟨b,r⟩ := recover_spec S hy
      by_contra! lt
      have eq := S.inject _ (Nat.zero_le _) _ _ a b
        (le_antisymm (by rw [l,r]; exact le) (inc b a lt.le))
      exact lt.ne eq.symm
    · right
      intro x y hx hy le
      obtain ⟨a,l⟩ := recover_spec S hx
      obtain ⟨b,r⟩ := recover_spec S hy
      by_contra! lt
      exact lt.ne (S.inject _ (Nat.zero_le _) _ _ a b
        (le_antisymm (by rw [l,r]; exact le) (dec a b lt.le)))
  inj := by
    intro x y hx hy eq
    exact (recover_spec S hx).2.symm.trans
      ((congrArg (S.level 0) eq).trans (recover_spec S hy).2)
  full := by
    rintro _ y _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ l r
    have hy := S.convex (recover_spec S ha).1 (recover_spec S hb).1 l r
    exact ⟨S.level 0 y,⟨_,hy,rfl⟩,recover_level S hy⟩

noncomputable def normalized (S : Physical) :=
  (rechart S).single (S.image _ (Nat.zero_le _)) S.cyclic

theorem first_eq (S : Physical) (x : ℝ) (hx : (normalized S).dom x) :
    (normalized S).level 0 x = x := (recover_spec S hx).2

theorem first_pl (S : Physical) : PLOn (normalized S).dom ((normalized S).level 0) :=
  (PLOn.translate (normalized S).convex 0).congr
    (fun x hx => (add_zero x).trans (first_eq S x hx).symm)

variable {n : ℕ} {mate : Tick → Option Tick} (L : Space n mate)

noncomputable def layer : Space n mate where
  rows := fun j => normalized (L.rows j)
  separate := fun j i k l _ _ hi hl ha hb =>
    L.separate j i k l _ _ hi hl (recover_spec _ ha).1 (recover_spec _ hb).1
  links := fun j _ ha => L.links j _ (recover_spec _ ha).1
  cyclicWords := L.cyclicWords

theorem any (j : Fin n) (P : ℝ → Prop) :
    (∃ a, ((layer L).rows j).dom a ∧ P (recover (L.rows j) a)) ↔
      ∃ t, (L.rows j).dom t ∧ P t := by
  constructor
  · rintro ⟨a,h,g⟩
    exact ⟨_,(recover_spec _ h).1,g⟩
  · rintro ⟨t,h,g⟩
    exact ⟨(L.rows j).level 0 t,⟨t,h,rfl⟩,by rw [recover_level _ h]; exact g⟩

theorem row (j : Fin n) (z : ℕ) (a : Set Cell × ℝ) :
    (∃ t, (layer L).rowAt j z t a) ↔ ∃ t, L.rowAt j z t a := by
  constructor
  · rintro ⟨t,i,h,g⟩
    exact ⟨_,i,(recover_spec _ h).1,g⟩
  · rintro ⟨t,i,h,g⟩
    refine ⟨(L.rows j).level 0 t,i,⟨t,h,rfl⟩,?_⟩
    change ((L.rows j).entry (recover _ _) z).1 = _
    rw [recover_level _ h]
    exact g

theorem covered (a : Set Cell × ℝ) : (layer L).covered a ↔ L.covered a :=
  exists_congr fun j => exists_congr fun i => row L j i a

theorem touches (j : Fin n) (x : Tick) : (layer L).touches j x ↔ L.touches j x :=
  exists_congr fun i => row L j i x.1

theorem pathOnly (a : Set Cell × ℝ) : (layer L).pathOnly a ↔ L.pathOnly a := by
  constructor
  · intro g j i t h
    obtain ⟨z,hz⟩ := (row L j i a).mpr ⟨t,h⟩
    exact g j i z hz
  · intro g j i t h
    obtain ⟨z,hz⟩ := (row L j i a).mp ⟨t,h⟩
    exact g j i z hz

theorem primitive (x y : Tick) : (layer L).Primitive x y ↔ L.Primitive x y :=
  exists_congr fun j => any L j (fun t => (L.rows j).Adj t x y)

theorem offer (w : Word Tick) : (layer L).offer w ↔ L.offer w := by
  refine or_congr Iff.rfl (or_congr ?_ ?_)
  · exact exists_congr fun j => and_congr Iff.rfl (any L j (fun t => ∃ r x y,
      outward (matchOf mate) ((L.rows j).entry t) (L.rows j).d r = x ++ (w ++ y)))
  · exact exists_congr fun j => and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun e => forall_congr' fun _ => and_congr
        (touches L j e.1) (touches L j e.2)))

theorem live (j : Fin n) :
    (∃ t, ((layer L).rows j).dom t) ↔ ∃ t, (L.rows j).dom t := by
  change (∃ x t, (L.rows j).dom t ∧ (L.rows j).level 0 t = x) ↔ _
  exact ⟨fun ⟨_,t,h,_⟩ => ⟨t,h⟩,fun ⟨t,h⟩ => ⟨_,t,h,rfl⟩⟩

theorem indices :
    liveIndices (fun j => ((layer L).rows j).dom) = liveIndices (fun j => (L.rows j).dom) := by
  unfold liveIndices
  congr 1
  funext j
  simp only [live L j]

theorem size : Plan.Round.size (layer L) = Plan.Round.size L :=
  congrArg List.length (indices L)

theorem rows : rowsAt (layer L) = rowsAt L := by
  unfold rowsAt
  rw [indices]
  rfl

end MISR.Integration.RealPL
