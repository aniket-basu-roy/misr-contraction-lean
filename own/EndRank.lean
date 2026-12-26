module
public import Cases

/-!
# Simultaneous cuts at the range endpoints

For each endpoint, count its weak and strict lower tests at each leg.
Along an increasing graph every bit is monotone. Distinct records
therefore have distinct ranks, even at a singleton or repeated endpoint.
This count does not require sorting the endpoint list.
-/
@[expose] public section
namespace MISR.Walk.Marked

noncomputable def rankBit (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

theorem rankBit_le (p : Prop) : rankBit p ≤ 1 := by
  unfold rankBit
  split <;> decide

theorem rankBit_mono {p q : Prop} (h : p → q) : rankBit p ≤ rankBit q := by
  by_cases a : p
  · simp [rankBit,a,h a]
  · simp [rankBit,a]

theorem rankBit_iff {p q : Prop} : rankBit p = rankBit q ↔ (p ↔ q) := by
  by_cases a : p <;> by_cases b : q <;> simp [rankBit,a,b]

variable {X : Type} [LE X] [LT X]

noncomputable def endScore (e x : X) := rankBit (e ≤ x) + rankBit (e < x)

noncomputable def endRank (E : List X) (x y : X) : Nat :=
  match E with
  | [] => 0
  | e :: es => endScore e x + endScore e y + endRank es x y

theorem endScore_le (e x : X) : endScore e x ≤ 2 :=
  Nat.add_le_add (rankBit_le _) (rankBit_le _)

theorem endRank_le (E : List X) (x y : X) : endRank E x y ≤ 4*E.length := by
  induction E with
  | nil => simp [endRank]
  | cons e E ih =>
    have a := endScore_le e x
    have b := endScore_le e y
    rw [endRank,List.length_cons]
    omega

variable [Std.IsLinearOrder X] [Std.LawfulOrderLT X]

theorem endScore_mono (e : X) {x u : X} (a : x ≤ u) : endScore e x ≤ endScore e u :=
  Nat.add_le_add (rankBit_mono (fun h => Std.le_trans h a))
    (rankBit_mono (fun h => Std.lt_of_lt_of_le h a))

theorem endScore_sides (e : X) {x u : X} (a : x ≤ u) (eq : endScore e x = endScore e u) :
    Sides e x u := by
  have w : rankBit (e ≤ x) ≤ rankBit (e ≤ u) := rankBit_mono (fun h => Std.le_trans h a)
  have s : rankBit (e < x) ≤ rankBit (e < u) := rankBit_mono (fun h => Std.lt_of_lt_of_le h a)
  unfold endScore at eq
  refine ⟨?_,rankBit_iff.mp (by omega)⟩
  rw [← Std.not_le,← Std.not_le]
  exact not_congr (rankBit_iff.mp (by omega))

theorem endRank_mono (E : List X) {x y u v : X} (a : x ≤ u) (b : y ≤ v) :
    endRank E x y ≤ endRank E u v := by
  induction E with
  | nil => exact Nat.le_refl _
  | cons e E ih =>
    rw [endRank,endRank]
    exact Nat.add_le_add (Nat.add_le_add (endScore_mono e a) (endScore_mono e b)) ih

theorem endRank_sides (E : List X) {x y u v : X} (a : x ≤ u) (b : y ≤ v)
    (eq : endRank E x y = endRank E u v) {e : X} (h : e ∈ E) :
    Sides e x u ∧ Sides e y v := by
  induction E with
  | nil => contradiction
  | cons d E ih =>
    have s := endScore_mono d a
    have t := endScore_mono d b
    have w := endRank_mono E a b
    rw [endRank,endRank] at eq
    rcases List.mem_cons.mp h with rfl|m
    · exact ⟨endScore_sides _ a (by omega),endScore_sides _ b (by omega)⟩
    · exact ih (by omega) m

theorem endScore_congr {e x u : X} (s : Sides e x u) : endScore e x = endScore e u := by
  have weak : e ≤ x ↔ e ≤ u := by
    rw [← Std.not_lt,← Std.not_lt]
    exact not_congr s.1
  unfold endScore
  rw [rankBit_iff.mpr weak,rankBit_iff.mpr s.2]

theorem endRank_congr (E : List X) {x y u v : X}
    (h : ∀ e ∈ E, Sides e x u ∧ Sides e y v) : endRank E x y = endRank E u v := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    obtain ⟨s,t⟩ := h e List.mem_cons_self
    rw [endRank,endRank,endScore_congr s,endScore_congr t,ih (fun d m => h d (List.mem_cons_of_mem _ m))]

theorem endRank_iff (E : List X) {x y u v : X} (a : x ≤ u) (b : y ≤ v) :
    endRank E x y = endRank E u v ↔ ∀ e ∈ E, Sides e x u ∧ Sides e y v :=
  ⟨fun eq _ h => endRank_sides E a b eq h,endRank_congr E⟩

end MISR.Walk.Marked
