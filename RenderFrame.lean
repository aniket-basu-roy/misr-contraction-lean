module
public import RenderCycles
public import GlobalRender
@[expose] public section

/-! Given a rebuilt native layer with one chart per cyclic slot, construct
the entire frame at the current level. The total number of rendered rows
is bounded by the sum of primitive rows over all versions. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Bands Lax610153.CyclicStrip
open Lax610153.Spines Lax610153.Levels Lax610153.RowAccounting
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Integration.Global
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {k : ℕ}
    {h : Level S B (m k) (s k)}

theorem Layout.inj {n m i s : ℕ} {mate : Tick → Option Tick}
    {L : Space n mate} (D : Layout L m i s) : Function.Injective D.ring := by
  intro a b eq
  obtain ⟨t,d⟩ := a.property.1
  have touch : L.touches a.val ((L.rows a.val).entry t 0) := ⟨0,t,Nat.zero_le _,d,rfl⟩
  have p := (D.touch _ _).mp touch
  exact D.apart p (by rw [← eq]; exact p)

noncomputable def Layout.lookup {n m i s : ℕ} {mate : Tick → Option Tick}
    {L : Space n mate} (D : Layout L m i s) : Reseal.Atlas m i D.layer :=
  fun C hc => (show D.ring (Classical.choose hc) = C from Classical.choose_spec hc) ▸
    D.chart (Classical.choose hc)

theorem Layout.lookup_at {n m i s : ℕ} {mate : Tick → Option Tick}
    {L : Space n mate} (D : Layout L m i s) (j : Loop L) (hj : D.ring j ∈ D.layer.rings) :
    D.lookup _ hj = D.chart j := by
  have aux (u : Loop L) (e : D.ring u = D.ring j) :
      (e ▸ D.chart u : Reseal.Chart m i (D.ring j)) = D.chart j := by
    obtain rfl := D.inj e
    rfl
  exact aux (Classical.choose hj) (Classical.choose_spec hj)

structure Stage (h : Level S B (m k) (s k)) where
  N : ℕ
  mate : Tick → Option Tick
  L : ℕ → Space N mate
  cap : ∀ v : Fin (m k), ∀ j, ((L v.val).rows j).cyclic = true →
    (∃ t, ((L v.val).rows j).dom t) → ((L v.val).rows j).d + 1 ≤ 2^(m k)
  history : Staggered (Set Cell) ℝ (m k) (oldOffers L)
  common : ∀ x y, mate x = some y → h.book.P x y
  own : ∀ v : Fin (m k), Owns (L v.val) (states h.book)
  sound : ∀ v : Fin (m k), Sound (L v.val) h.book
  display : ∀ v : Fin (m k), Layout (L v.val) (m k) v.val (s k)

namespace Stage
variable (F : Stage h)

noncomputable def frame : FrameData h where
  N := F.N
  mate := F.mate
  L := F.L
  M := fun v => (F.display v).layer
  W := fun v => ((F.display v).paths F.common (F.own v)).choose
  cap := by
    rintro v _ ⟨j,rfl⟩
    rw [← (F.display v).height]
    exact F.cap v _ j.property.2 j.property.1
  hist := F.history
  common := F.common
  loc := F.own
  rings := fun v => (F.display v).rings (F.own v) (F.sound v)
  reverse := fun _ _ _ => path_reverse
  away := fun v _ _ => (F.display v).away
  tiling := fun v => ((F.display v).paths F.common (F.own v)).choose_spec.1
  read := by
    intro v
    refine ⟨fun _ _ => path_read,?_⟩
    rintro _ ⟨j,rfl⟩
    obtain ⟨t,d⟩ := j.property.1
    exact ⟨_,t,d,((F.display v).height j).symm⟩
  charts := fun v => (F.display v).lookup
  installed := by
    rintro v _ ⟨j,rfl⟩
    erw [(F.display v).lookup_at]
    exact (F.display v).available j

theorem cost : F.frame.size ≤ pad h + primitiveRows (m k) F.L := by
  have e : (List.finRange (m k)).toFinset = Finset.univ := by ext; simp
  have eq : primitiveRows (m k) F.L = ∑ v : Fin (m k), rowsAt (F.L v.val) := by
    rw [← e,List.sum_toFinset _ (List.nodup_finRange _)]
    rfl
  rw [FrameData.size,eq]
  exact Nat.add_le_add_left (Finset.sum_le_sum (fun v _ =>
    ((F.display v).paths F.common (F.own v)).choose_spec.2.1)) _

theorem present_iff {v : Fin (m k)} {i : ι} :
    F.frame.present v i ↔ i ∈ h.q.free ∨
      ∃ j e, j.bar = S i ∧ ActualEdge h.A h.book.R j e ∧
        (path (F.L v.val) e.1 e.2 ∨ ∃ a, guard ((F.display v).ring a) e.1 e.2 ∧
          (((F.display v).chart a).flag e = false ∨ ((F.display v).chart a).retain e)) := by
  apply or_congr Iff.rfl
  refine exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl
    (and_congr Iff.rfl (or_congr Iff.rfl ?_))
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
