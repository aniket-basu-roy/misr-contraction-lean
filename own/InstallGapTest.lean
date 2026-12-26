module
public import InstallGap

/-! # Singleton cuts on a live strip with empty padding -/
@[expose] public section
namespace MISR.Walk.Overlay

theorem liveCount_eq {N : Nat} {X : Type} (s : Fin N → X → Prop)
    (h : ∀ i, ∃ x, s i x) : liveCount s = N := by
  classical
  have all : liveIndices s = List.finRange N := by
    unfold liveIndices
    exact List.filter_eq_self.mpr fun i _ => decide_eq_true (h i)
  rw [liveCount,all,List.length_finRange]

namespace GapTest

def old (i : Fin 2) (x : Nat) := i = 0 ∧ x ≤ 4

def removed (a : Bool) (x : Nat) := x = if a then 3 else 1

theorem count : liveCount old = 1 := by
  have eq : liveIndices old = [0] := by
    have z : ∃ x, old 0 x := ⟨0,rfl,by decide⟩
    have o : ¬ ∃ x, old 1 x := by rintro ⟨x,h,_⟩; contradiction
    rw [liveIndices,show List.finRange 2 = [0,1] from by decide]
    simp [z,o]
  rw [liveCount,eq]; rfl

/-- Removing two singleton parameters leaves exactly three intervals.
The middle parameter survives as a singleton even if it is auxiliary.
The empty padded list contributes nothing. -/
theorem three :
    ∃ g : List (GapSlice Nat 2), g.Nodup ∧ g.length = 3 ∧
      (∀ i x, (∃ z ∈ g, z.idx = i ∧ z.dom x) ↔
        i = 0 ∧ (x = 0 ∨ x = 2 ∨ x = 4)) ∧
      ∃ z ∈ g, z.idx = 0 ∧ ∀ x, z.dom x ↔ x = 2 := by
  have sc : ∀ i, ConvexI (old i) :=
    fun _ _ _ _ hx hy _ yz => ⟨hx.1,Nat.le_trans yz hy.2⟩
  obtain ⟨g,nd,cap,cov,_⟩ := gap_cover old sc [false,true] (fun _ => 0)
    removed (fun a _ => point_convex (if a then 3 else 1))
  rw [count] at cap
  have test (i : Fin 2) (x : Nat) :
      (∃ z ∈ g, z.idx = i ∧ z.dom x) ↔ i = 0 ∧ (x = 0 ∨ x = 2 ∨ x = 4) := by
    rw [cov]
    simp [old,removed]
    omega
  obtain ⟨a,ha,ia,da⟩ := (test 0 0).mpr ⟨rfl,.inl rfl⟩
  obtain ⟨b,hb,ib,db⟩ := (test 0 2).mpr ⟨rfl,.inr (.inl rfl)⟩
  obtain ⟨c,hc,ic,dc⟩ := (test 0 4).mpr ⟨rfl,.inr (.inr rfl)⟩
  have no1 (z : GapSlice Nat 2) (h : z ∈ g) (iz : z.idx = 0) (d : z.dom 1) : False := by
    have h := ((test 0 1).mp ⟨z,h,iz,d⟩).2
    omega
  have no3 (z : GapSlice Nat 2) (h : z ∈ g) (iz : z.idx = 0) (d : z.dom 3) : False := by
    have h := ((test 0 3).mp ⟨z,h,iz,d⟩).2
    omega
  have middle (x : Nat) : b.dom x ↔ x = 2 := by
    refine ⟨fun dx => ?_,by rintro rfl; exact db⟩
    rcases ((test 0 x).mp ⟨b,hb,ib,dx⟩).2 with e|e|e
    · subst x
      exact False.elim (no1 b hb ib (b.convex dx db (by decide) (by decide)))
    · exact e
    · subst x
      exact False.elim (no3 b hb ib (b.convex db dx (by decide) (by decide)))
  have ab : a ≠ b := by rintro rfl; have := (middle 0).mp da; contradiction
  have bc : b ≠ c := by rintro rfl; have := (middle 4).mp dc; contradiction
  have ac : a ≠ c := by rintro rfl; exact no1 a ha ia (a.convex da dc (by decide) (by decide))
  have distinct : [a,b,c].Nodup := by simp [ab,bc,ac]
  have sub : [a,b,c] ⊆ g := by
    intro z hz
    simp at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  have low : 3 ≤ g.length := distinct.length_le_of_subset sub
  exact ⟨g,nd,Nat.le_antisymm cap low,test,b,hb,ib,middle⟩

end GapTest
end MISR.Walk.Overlay
