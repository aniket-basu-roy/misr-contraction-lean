module
public import RealPLNormalize
@[expose] public section

/-! Only path coordinates need normalization before a new simultaneous
overlay. Every cyclic strip, first chart and table is preserved literally. -/
namespace MISR.Integration.Iteration.Norm
open Lax610153.Groups Lax610153.TimeRanges
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Marked
open Destination Destination.Native
open scoped Classical

def D (S : Physical) : ℝ → Prop :=
  if S.cyclic then S.dom else RealPL.first S

noncomputable def old (S : Physical) : ℝ → ℝ :=
  if S.cyclic then id else RealPL.recover S

theorem conv (S : Physical) : ConvexI (D S) := by
  unfold D
  split
  · exact S.convex
  · exact S.image 0 (Nat.zero_le _)

theorem inside (S : Physical) (t : ℝ) (h : D S t) : S.dom (old S t) := by
  unfold old
  unfold D at h
  split
  · rename_i yes
    rw [if_pos yes] at h
    exact h
  · rename_i no
    rw [if_neg no] at h
    exact (RealPL.recover_spec S h).1

theorem onto (S : Physical) (t : ℝ) (h : S.dom t) : ∃ v, D S v ∧ old S v = t := by
  unfold D old
  by_cases yes : S.cyclic = true
  · rw [if_pos yes, if_pos yes]
    exact ⟨_,h,rfl⟩
  · rw [if_neg yes, if_neg yes]
    exact ⟨_,⟨_,h,rfl⟩,RealPL.recover_level S h⟩

noncomputable def chart (S : Physical) : Strip.Chart S (D S) where
  toOld := old S
  inside := inside S
  orient := by
    unfold D old
    by_cases yes : S.cyclic = true
    · rw [if_pos yes,if_pos yes]
      exact .inl fun _ _ _ _ h => h
    · rw [if_neg yes,if_neg yes]
      exact (RealPL.rechart S).orient
  inj := by
    unfold D old
    by_cases yes : S.cyclic = true
    · rw [if_pos yes,if_pos yes]
      exact fun _ _ _ _ h => h
    · rw [if_neg yes,if_neg yes]
      exact (RealPL.rechart S).inj
  full := by
    rintro _ _ _ ⟨a,h,rfl⟩ ⟨b,g,rfl⟩ xy yz
    exact onto S _ (S.convex (inside S _ h) (inside S _ g) xy yz)

noncomputable def strip (S : Physical) :=
  (chart S).single (conv S) S.cyclic

theorem same (S : Physical) (h : S.cyclic = true) : strip S = S := by
  cases S
  dsimp only at h
  simp only [strip, Strip.Chart.single, chart, D, old, h, if_true, id]

theorem first (S : Physical) (plain : S.cyclic = false) (t : ℝ)
    (d : (strip S).dom t) : (strip S).level 0 t = t := by
  change D S t at d
  change S.level 0 (old S t) = t
  simp only [D,old,plain,Bool.false_eq_true,if_false] at d ⊢
  exact (RealPL.recover_spec S d).2

variable {n : ℕ} {mate : Tick → Option Tick} (L : Space n mate)

noncomputable def layer : Space n mate where
  rows := fun j => strip (L.rows j)
  separate := fun j i k l a b hi hl ha hb =>
    L.separate j i k l _ _ hi hl (inside _ a ha) (inside _ b hb)
  links := fun j t h => L.links j _ (inside _ t h)
  cyclicWords := L.cyclicWords

theorem any (j : Fin n) (P : ℝ → Prop) :
    (∃ a, ((layer L).rows j).dom a ∧ P (old (L.rows j) a)) ↔
      ∃ t, (L.rows j).dom t ∧ P t := by
  constructor
  · rintro ⟨a,h,g⟩
    exact ⟨_,inside _ _ h,g⟩
  · rintro ⟨t,h,g⟩
    obtain ⟨a,ha,e⟩ := onto _ _ h
    exact ⟨a,ha,by rw [e]; exact g⟩

theorem row (j : Fin n) (z : ℕ) (a : Set Cell × ℝ) :
    (∃ t, (layer L).rowAt j z t a) ↔ ∃ t, L.rowAt j z t a := by
  constructor
  · rintro ⟨t,i,h,g⟩
    exact ⟨_,i,inside _ _ h,g⟩
  · rintro ⟨t,i,h,g⟩
    obtain ⟨b,hb,e⟩ := onto _ _ h
    refine ⟨b,i,hb,?_⟩
    change ((L.rows j).entry (old (L.rows j) b) z).1 = _
    rw [e]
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
    (∃ t, ((layer L).rows j).dom t) ↔ ∃ t, (L.rows j).dom t :=
  ⟨fun ⟨t,h⟩ => ⟨_,inside _ t h⟩,fun ⟨t,h⟩ =>
    let a := onto _ t h
    ⟨a.choose,a.choose_spec.1⟩⟩

theorem indices :
    liveIndices (fun j => ((layer L).rows j).dom) = liveIndices (fun j => (L.rows j).dom) := by
  unfold liveIndices
  congr 1
  funext j
  simp only [live L j]

theorem size : Plan.Round.size (layer L) = Plan.Round.size L :=
  congrArg List.length (indices L)

theorem total (M : ℕ) (G : ℕ → Space n mate) :
    Plan.Round.total M (fun i => layer (G i)) = Plan.Round.total M G := by
  simp only [Plan.Round.total,size]

theorem allOffers (G : ℕ → Space n mate) : oldOffers (fun i => layer (G i)) = oldOffers G :=
  funext fun i => funext fun w => propext (offer (G i) w)

end MISR.Integration.Iteration.Norm
