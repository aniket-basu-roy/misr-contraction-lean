module
public import StaggerTests

/-! # Transfer along a directed list, including a marked phase opened as a path

Target edges must occur at successive source indices. The test examines
exactly the two copies of each used link, and only the interior switches.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
variable {P X : Type}
    {T : Copy P X → Option (Copy P X)} {src dst u : Word (Copy P X)}

def Sent (T : Copy P X → Option (Copy P X)) (e f : Copy P X × Copy P X) :=
  T e.1 = some f.1 ∧ T e.2 = some f.2

def Along (T : Copy P X → Option (Copy P X)) (src dst : Word (Copy P X)) :=
  Switches flip dst ∧ ∃ s : Nat, ∃ h : s + dst.length ≤ src.length,
    ∀ j, (hj : j < dst.length) → Sent T (src[s+j]'(by omega)) (dst[j])

theorem carries_iff_sent :
    Carries T src dst ↔ ∃ h : src.length = dst.length,
      ∀ j, (hj : j < dst.length) → Sent T (src[j]'(by omega)) (dst[j]) := by
  induction src generalizing dst with
  | nil =>
    cases dst with
    | nil => exact ⟨fun _ => ⟨rfl,fun _ n => by simp at n⟩,fun _ => True.intro⟩
    | cons f v => simp [Carries]
  | cons e t ih =>
    cases dst with
    | nil => simp [Carries]
    | cons f v =>
      constructor
      · intro g
        obtain ⟨le,hh⟩ := ih.mp g.2.2
        refine ⟨by simp [le],?_⟩
        rintro (_|i) hi
        · exact ⟨g.1,g.2.1⟩
        · exact hh i (by simpa using hi)
      · rintro ⟨le,hh⟩
        have h0 := hh 0 (by simp)
        exact ⟨h0.1,h0.2,ih.mpr ⟨by simpa using le,fun i hi => hh (i+1) (by simpa using hi)⟩⟩

theorem Along.factor (h : Along T src dst) :
    ∃ u, (∃ x y, src = x ++ (u ++ y)) ∧ Carries T u dst := by
  obtain ⟨_,s,lim,hh⟩ := h
  let t := src.drop s
  have le : dst.length ≤ t.length := by unfold t; rw [List.length_drop]; omega
  refine ⟨t.take dst.length,⟨src.take s,t.drop dst.length,?_⟩,?_⟩
  · rw [List.take_append_drop]; exact (List.take_append_drop s src).symm
  · refine carries_iff_sent.mpr ⟨List.length_take_of_le le,?_⟩
    intro j hj
    unfold t
    rw [List.getElem_take,List.getElem_drop]
    exact hh j hj

theorem along_of_factor (sw : Switches flip dst)
    (sub : ∃ x y, src = x ++ (u ++ y)) (h : Carries T u dst) : Along T src dst := by
  obtain ⟨x,y,rfl⟩ := sub
  obtain ⟨le,hh⟩ := carries_iff_sent.mp h
  refine ⟨sw,x.length,by simp [le],?_⟩
  intro j hj
  rw [← List.getElem_drop (xs:=x ++ (u ++ y)) (i:=x.length) (j:=j)
    (h:=by rw [List.drop_left,List.length_append]; omega)]
  simp only [List.drop_left,List.getElem_append_left (show j < u.length by omega)]
  exact hh j hj

end MISR.Walk.Overlay.Cyclic
