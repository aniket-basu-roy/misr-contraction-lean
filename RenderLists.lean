module
public import RenderFrame
public import GlobalWrite
@[expose] public section

/-! List accounting and physical safety of the generated frame. Each
nonempty slot is charged at most once, regardless of its length. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Bands Lax610153.CyclicStrip
open Lax610153.Spines Lax610153.Levels Lax610153.RowAccounting
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Integration.Global
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {k : ℕ}
    {h : Level S B (m k) (s k)}

theorem Layout.count {n m i s : ℕ} {mate : Tick → Option Tick}
    {L : Space n mate} (D : Layout L m i s) :
    (plainSlots L).ncard + D.layer.rings.ncard ≤ Plan.Round.size L := by
  let lists := liveIndices (fun j => (L.rows j).dom)
  let cyc := {j : Fin n | (∃ t, (L.rows j).dom t) ∧ (L.rows j).cyclic = true}
  have finite : cyc.Finite := Set.finite_univ.subset (Set.subset_univ _)
  have count : D.layer.rings.ncard ≤ cyc.ncard := by
    change (Set.range D.ring).ncard ≤ _
    rw [Set.ncard_range_of_injective D.inj]
    exact le_refl _
  have dis : Disjoint (plainSlots L) cyc :=
    Set.disjoint_left.mpr (fun _ p q => Bool.false_ne_true (p.2.symm.trans q.2))
  have sub : plainSlots L ∪ cyc ⊆ (lists.toFinset : Set (Fin n)) := by
    intro j hj
    exact List.mem_toFinset.mpr ((mem_liveIndices _ _).mpr (hj.elim And.left And.left))
  have nd : lists.Nodup := (List.nodup_finRange _).filter _
  apply (Nat.add_le_add_left count _).trans
  rw [← Set.ncard_union_eq dis (Set.finite_univ.subset (Set.subset_univ _)) finite]
  apply (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans_eq
  rw [Set.ncard_coe_finset,List.toFinset_card_of_nodup nd]
  rfl

namespace Stage
variable (F : Stage h)

theorem list_cost : F.frame.lists ≤ Plan.Round.total (m k) F.L := by
  have e : (List.finRange (m k)).toFinset = Finset.univ := by ext; simp
  have eq : Plan.Round.total (m k) F.L = ∑ v : Fin (m k), Plan.Round.size (F.L v.val) := by
    rw [← e,List.sum_toFinset _ (List.nodup_finRange _)]
    rfl
  rw [FrameData.lists,eq]
  exact Finset.sum_le_sum (fun v _ => (Nat.add_le_add_right
    ((F.display v).paths F.common (F.own v)).choose_spec.2.2 _).trans (F.display v).count)

def kept (v : Fin (m k)) (e : Tick × Tick) :=
  path (F.L v.val) e.1 e.2 ∨ ∃ a, guard ((F.display v).ring a) e.1 e.2 ∧
    (((F.display v).chart a).flag e = false ∨ ((F.display v).chart a).retain e)

theorem safe_iff (v : Fin (m k)) (e : Tick × Tick) : F.frame.safe v e ↔ F.kept v e := by
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨_,⟨a,rfl⟩,g,ok⟩
    change ((F.display v).lookup _ _).flag _ = false ∨ ((F.display v).lookup _ _).retain _ at ok
    erw [(F.display v).lookup_at] at ok
    exact ⟨a,g,ok⟩
  · rintro ⟨a,g,ok⟩
    refine ⟨_,⟨a,rfl⟩,g,?_⟩
    change ((F.display v).lookup _ _).flag _ = false ∨ ((F.display v).lookup _ _).retain _
    erw [(F.display v).lookup_at]
    exact ok

end Stage
end MISR.Integration.Destination.Native.Render
