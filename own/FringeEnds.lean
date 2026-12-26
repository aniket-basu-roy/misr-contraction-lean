module
public import FringeGeometry
public import RankCount

/-! # Splitting simultaneously at the four geometric ends

The two own-range endpoint comparisons of the target are already encoded
by the source, by the extension law. The remaining six comparisons take
scores 0,1,2. Their sum on the graph is between 3 and 9, so endpoint
refinement can add at most six restrictions over the whole atom.
-/
@[expose] public section
namespace MISR.Walk.Marked
open Overlay Lean.Grind

variable {X : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]

theorem score_self (e : X) : endScore e e = 1 := by
  simp [endScore,rankBit,Std.le_refl,show ¬ e < e from Std.lt_irrefl]

omit [Std.IsLinearOrder X] in
theorem score_above {e x : X} (h : e < x) : endScore e x = 2 := by
  simp [endScore,rankBit,h,Std.le_of_lt h]

theorem score_below {e x : X} (h : x < e) : endScore e x = 0 := by
  simp [endScore,rankBit,Std.not_le.mpr h,Std.not_lt.mpr (Std.le_of_lt h)]

theorem lower_score {a b x y : X} (ax : a ≤ x) (by' : b ≤ y) :
    3 ≤ endScore a x + endScore a y + endScore b x := by
  have one : 1 ≤ endScore a x := score_self a ▸ endScore_mono a ax
  rcases Std.lt_trichotomy a b with l|e|g
  · rw [score_above (Std.lt_of_lt_of_le l by')]
    omega
  · subst b
    have two : 1 ≤ endScore a y := score_self a ▸ endScore_mono a by'
    omega
  · rw [score_above (Std.lt_of_lt_of_le g ax)]
    omega

theorem upper_score {a b x y : X} (xa : x ≤ a) (yb : y ≤ b) :
    endScore a x + endScore a y + endScore b x ≤ 3 := by
  have one : endScore a x ≤ 1 := score_self a ▸ endScore_mono a xa
  rcases Std.lt_trichotomy a b with l|e|g
  · rw [score_below (Std.lt_of_le_of_lt xa l)]
    have := endScore_le a y
    omega
  · subst b
    have two : endScore a y ≤ 1 := score_self a ▸ endScore_mono a yb
    omega
  · rw [score_below (Std.lt_of_le_of_lt yb g)]
    have := endScore_le b x
    omega

namespace Charts
variable [Field X] [OrderedRing X]
    {P : Type} {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    {j : Fin m} (A : Charts H s j) (c : Complete X)


noncomputable def score (x : X) : Nat :=
  let W := A.window c
  endRank [W.low false,W.high false] x ((A.line c).map false x) +
    endScore (W.low true) x + endScore (W.high true) x

noncomputable def rank (x : X) := min 6 (A.score c x - 3)

theorem rank_le (x : X) : A.rank c x ≤ 6 := Nat.min_le_left _ _

theorem score_bounds {x : X} (hx : H.imageAt s j false x) :
    3 ≤ A.score c x ∧ A.score c x ≤ 9 := by
  let W := A.window c
  let y := (A.line c).map false x
  have hy : H.imageAt s j true y := A.target c ⟨hx,rfl⟩
  have i := (W.side false).bounds hx
  have d := (W.side true).bounds hy
  have low : 3 ≤ endScore (W.low false) x + endScore (W.low false) y +
      endScore (W.low true) x := lower_score i.1 d.1
  have high : endScore (W.high false) x + endScore (W.high false) y +
      endScore (W.high true) x ≤ 3 := upper_score i.2 d.2
  have p := endScore_le (W.low false) x
  have q := endScore_le (W.low false) y
  have r := endScore_le (W.low true) x
  change 3 ≤ endRank [W.low false,W.high false] x y +
    endScore (W.low true) x + endScore (W.high true) x ∧
    endRank [W.low false,W.high false] x y +
    endScore (W.low true) x + endScore (W.high true) x ≤ 9
  simp only [endRank]
  omega

theorem rank_mono (x u : X) (a : x ≤ u) : A.rank c x ≤ A.rank c u := by
  let W := A.window c
  have b := ((A.line c).le false x u).mpr a
  have h : A.score c x ≤ A.score c u :=
    Nat.add_le_add (Nat.add_le_add (endRank_mono [W.low false,W.high false] a b)
      (endScore_mono (W.low true) a)) (endScore_mono (W.high true) a)
  unfold rank
  omega

/-- Comparisons with an image endpoint are transported by the increasing
extension, even when that endpoint is excluded. -/
theorem carry_sides {a b x u y v : X} (e : (A.line c).map false a = b)
    (f : (A.line c).map false x = y) (g : (A.line c).map false u = v)
    (sides : Sides a x u) : Sides b y v := by
  rw [← e,← f,← g]
  simpa only [Sides,Auto.mono] using sides

theorem rank_sides_le {x y u v : X} (a : A.Rel c x y) (b : A.Rel c u v)
    (xu : x ≤ u) (eq : A.rank c x = A.rank c u) :
    ∀ e ∈ A.ends c, Sides e x u ∧ Sides e y v := by
  have p := A.score_bounds c a.1
  have q := A.score_bounds c b.1
  have se : A.score c x = A.score c u := by unfold rank at eq; omega
  let W := A.window c
  let E := [W.low false,W.high false]
  have yv := ((A.line c).le false x u).mpr xu
  rw [a.2,b.2] at yv
  have h := endRank_mono E xu yv
  have l := endScore_mono (W.low true) xu
  have r := endScore_mono (W.high true) xu
  change endRank E x ((A.line c).map false x) + endScore (W.low true) x +
    endScore (W.high true) x = endRank E u ((A.line c).map false u) +
    endScore (W.low true) u + endScore (W.high true) u at se
  rw [a.2,b.2] at se
  have same {e : X} (he : e ∈ E) := endRank_sides E xu yv (by omega) he
  have l₀ := same (e:=W.low false) List.mem_cons_self
  have r₀ := same (e:=W.high false) (List.mem_cons_of_mem _ List.mem_cons_self)
  have l₁ : Sides (W.low true) x u := endScore_sides _ xu (by omega)
  have r₁ : Sides (W.high true) x u := endScore_sides _ xu (by omega)
  intro e he
  simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact l₀
  · exact r₀
  · exact ⟨l₁,A.carry_sides c (A.endpoint_step c false) a.2 b.2 l₀.1⟩
  · exact ⟨r₁,A.carry_sides c (A.endpoint_step c true) a.2 b.2 r₀.1⟩

theorem rank_iff {x y u v : X} (a : A.Rel c x y) (b : A.Rel c u v) :
    A.rank c x = A.rank c u ↔ ∀ e ∈ A.ends c, Sides e x u ∧ Sides e y v := by
  constructor
  · intro eq
    rcases Std.le_total (a:=x) (b:=u) with h|h
    · exact A.rank_sides_le c a b h eq
    · intro e he
      have k := A.rank_sides_le c b a h eq.symm e he
      exact ⟨k.1.swap,k.2.swap⟩
  · intro same
    have p := A.endpoints c false
    have q := A.endpoints c true
    have h := endRank_congr [(A.window c).low false,(A.window c).high false]
      (x:=x) (y:=y) (u:=u) (v:=v) (by
        intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl
        · exact same _ p.1
        · exact same _ p.2)
    unfold rank
    simp only [score,a.2,b.2,h,endScore_congr (same _ q.1).1,endScore_congr (same _ q.2).1]

end Charts
end MISR.Walk.Marked
