module
public import InstallTests

/-! # A return, an exact cut point, and another return -/
@[expose] public section
namespace MISR.Walk.Opened.Run
variable {X C K : Type} [LT X] {m : Nat} {A : Offers C} {M : Matching C}
    {F : Classifier C} {S : System X C K m A M F} (Q : Run S)

theorem count_path : hits F Q.path = Q.n :=
  chain_hits (fun i _ hi => (Q.data i (by omega)).2.1)
    (fun i _ hi => Q.flagged i (by omega))

/-- A boundary point belongs to exactly the right cell in the common
coordinate. Reversal changes the order of the two labels only. -/
theorem boundary_pair (two : Q.n = 2) {j : Nat}
    (atZ : Q.point 1 = (S.grid Q.b).z j) :
    j = Q.lo + 1 ∧
    (∀ i, (S.grid Q.b).Own i (Q.point 1) ↔ i = j) ∧
    hits F Q.path = 2 ∧
    S.label (Q.jump 0) = (if Q.rev then j+1 else j) ∧
    S.label (Q.jump 1) = (if Q.rev then j else j+1) := by
  have own : (S.grid Q.b).Own j (Q.point 1) := atZ.symm ▸ (S.grid Q.b).endpoint j
  have eq := (S.grid Q.b).owner_unique own (Q.owned 1)
  have eq' := two
  unfold n at eq'
  have hj : j = Q.lo + 1 := by unfold cell at eq; split at eq <;> omega
  refine ⟨hj, fun i => ⟨fun h => (S.grid Q.b).owner_unique h own,fun h => h.symm ▸ own⟩,
    Q.count_path.trans two, ?_, ?_⟩
  · rw [Q.jump_label 0 (by omega)]
    cases h : Q.rev <;> simp only [cell,h, Bool.false_eq_true, ↓reduceIte] <;> omega
  · rw [Q.jump_label 1 (by omega)]
    cases h : Q.rev <;> simp only [cell,h, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem pair_permits (two : Q.n = 2) {j : Nat}
    (atZ : Q.point 1 = (S.grid Q.b).z j) (k : Nat) (hk : k < (S.family Q.b).size) :
    Q.permits ((S.family Q.b).atIdx k) ↔ k ≠ S.omitted Q.b ∧
      j % (S.family Q.b).size ≠ k ∧ (j+1) % (S.family Q.b).size ≠ k := by
  have mid := (Q.boundary_pair two atZ).1
  unfold n at two
  have endEq : Q.hi = Q.lo + 1 + 1 := by omega
  constructor
  · rintro ⟨l,hl,e,ne,z⟩
    obtain rfl := (S.family Q.b).distinct l k hl hk e
    exact ⟨ne,no_internal_cut z j (by omega) (by omega),
      no_internal_cut z (j+1) (by omega) (by omega)⟩
  · rintro ⟨ne,h,g⟩
    refine ⟨k,hk,rfl,ne,?_⟩
    rw [mid] at h g
    rw [endEq, zone, zone, ite_eq_right g, ite_eq_right h]
    omega


/-- Permission cannot be recovered from an alternative display of the word,
even one starting before the first primitive or ending farther along. -/
theorem boundary_offers (two : Q.n = 2) {j : Nat}
    (atZ : Q.point 1 = (S.grid Q.b).z j) (k : Nat) (hk : k < (S.family Q.b).size) :
    S.offers ((S.family Q.b).atIdx k) Q.path ↔ k ≠ S.omitted Q.b ∧
      j % (S.family Q.b).size ≠ k ∧ (j+1) % (S.family Q.b).size ≠ k := by
  have sub : Q.contains Q.path := ⟨[],[],by simp⟩
  have multi : 2 ≤ hits F Q.path := by simp [Q.count_path,two]
  constructor
  · intro hw
    obtain ⟨a,b,inside,avoid⟩ := Q.permission S.covers_self sub multi k hk hw
    obtain ⟨T,pt,st⟩ := hw
    rw [permits, ← Q.same_block T sub st multi] at pt
    obtain ⟨l,hl,eq,diff,_⟩ := pt
    have ne := (S.family Q.b).distinct l k hl hk eq
    subst l
    have m0 : Q.jump 0 ∈ Q.path := by simp [path,two,chain]
    have m1 : Q.jump 1 ∈ Q.path := by simp [path,two,chain]
    have u := inside _ m0 (Q.flagged 0 (by omega))
    have v := inside _ m1 (Q.flagged 1 (by omega))
    obtain ⟨_,_,_,left,right⟩ := Q.boundary_pair two atZ
    rw [left] at u
    rw [right] at v
    refine ⟨diff,avoid j ?_ ?_,avoid (j+1) ?_ ?_⟩ <;>
      cases h : Q.rev <;> simp [h] at u v <;> omega
  · exact fun h => ⟨Q,(Q.pair_permits two atZ k hk).mpr h,sub⟩

end MISR.Walk.Opened.Run
