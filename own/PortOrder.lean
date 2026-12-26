module
public import Coordinate

/-!
# Port signs force the return to preserve order

Read levels in the boundary orientation given by a port's sign.
Across a physical link this order reverses. At an intermediate vertex
the change of port reverses it once more. These rules are local, with
no hypothesis on the orientation of the recovered coordinates.
-/
@[expose] public section
namespace MISR.Walk.Overlay

structure PortSigns (P : Type) where
  sign : P → Bool → Bool
  opposite : ∀ p r, sign p (!r) = !(sign p r)

variable {U D P Y : Type} [LE U] [LE D] [LE Y] {N m : Nat}
    {mate : Copy P Y → Option (Copy P Y)} {L : Nat → Layer U P Y N mate}

/-- Used only for copies on one track. True is the positive port sign. -/
def PortSigns.before (σ : PortSigns P) (a b : Copy P Y) : Prop :=
  if σ.sign a.1.1 a.2 then a.1.2 ≤ b.1.2 else b.1.2 ≤ a.1.2

/-- Each adjacent pair of rows reverses boundary order on its linked ports. -/
def Strip.SignedBy (S : Strip U P Y) (σ : PortSigns P) : Prop :=
  ∀ i, i < S.d → ∀ u v, S.dom u → S.dom v →
    (σ.before (flip (S.entry u i)) (flip (S.entry v i)) ↔
     σ.before (S.entry v (i+1)) (S.entry u (i+1)))

/-- The same local sign rule, on the pending link itself. -/
def PairMap.SignedBy (p : PairMap D P Y) (σ : PortSigns P) : Prop :=
  ∀ x y, p.dom x → p.dom y →
    (σ.before (p.tip false x) (p.tip false y) ↔
     σ.before (p.tip true y) (p.tip true x))

namespace Strip
variable (S : Strip U P Y) (σ : PortSigns P)

theorem flip_before (u v : U) (i : Nat) :
    σ.before (flip (S.entry u i)) (flip (S.entry v i)) ↔
    σ.before (S.entry v i) (S.entry u i) := by
  simp only [PortSigns.before,flip,entry,σ.opposite]
  by_cases h : σ.sign (S.panel i) (S.port i) = true <;> simp [h]

theorem entry_order (links : S.SignedBy σ) (u v : U) (hu : S.dom u) (hv : S.dom v)
    (i : Nat) (hi : i ≤ S.d) :
    σ.before (S.entry u 0) (S.entry v 0) ↔ σ.before (S.entry u i) (S.entry v i) := by
  induction i with
  | zero => exact Iff.rfl
  | succ i ih =>
    have h := links i hi v u hv hu
    rw [S.flip_before] at h
    exact (ih (Nat.le_of_succ_le hi)).trans h

/-- For a one-row path this is just the sign switch at that vertex. -/
theorem tip_order (links : S.SignedBy σ) (r : Bool) (u v : U) (hu : S.dom u) (hv : S.dom v) :
    σ.before (S.tip r u) (S.tip r v) ↔ σ.before (S.tip (!r) v) (S.tip (!r) u) := by
  cases r
  · exact (S.entry_order σ links u v hu hv S.d (Nat.le_refl _)).trans
      (S.flip_before σ v u S.d).symm
  · exact (S.flip_before σ u v S.d).trans
      (S.entry_order σ links v u hv hu S.d (Nat.le_refl _)).symm

variable [Std.IsLinearOrder U] [Std.IsLinearOrder Y]

/-- The physical comparison at either fixed end is an order embedding
or its reverse, uniformly over the primitive parameter. -/
theorem tip_orientation (r : Bool) :
    (∀ u v, S.dom u → S.dom v → (σ.before (S.tip r u) (S.tip r v) ↔ u ≤ v)) ∨
    (∀ u v, S.dom u → S.dom v → (σ.before (S.tip r u) (S.tip r v) ↔ v ≤ u)) := by
  let i := S.lastRow r
  have hi := S.last_le r
  have plus (inc : ∀ ⦃u v⦄, S.dom u → S.dom v → u ≤ v → S.level i u ≤ S.level i v)
      (u v : U) (hu : S.dom u) (hv : S.dom v) : S.level i u ≤ S.level i v ↔ u ≤ v := by
    refine ⟨fun le => ?_, inc hu hv⟩
    rcases (Std.le_total : u ≤ v ∨ v ≤ u) with h|h
    · exact h
    · have e := S.inject i hi _ _ hu hv (Std.le_antisymm le (inc hv hu h))
      rw [e]; exact Std.le_refl _
  have minus (dec : ∀ ⦃u v⦄, S.dom u → S.dom v → u ≤ v → S.level i v ≤ S.level i u)
      (u v : U) (hu : S.dom u) (hv : S.dom v) : S.level i u ≤ S.level i v ↔ v ≤ u := by
    refine ⟨fun le => ?_, dec hv hu⟩
    rcases (Std.le_total : v ≤ u ∨ u ≤ v) with h|h
    · exact h
    · have e := S.inject i hi _ _ hu hv (Std.le_antisymm le (dec hu hv h))
      rw [e]; exact Std.le_refl _
  simp only [PortSigns.before,tip]
  by_cases h : σ.sign (S.panel (S.lastRow r)) (S.side r) = true
  case neg =>
    simp [h]
    rcases S.oriented i hi with inc|dec
    · exact Or.inr (fun u v hu hv => plus inc v u hv hu)
    · exact Or.inl (fun u v hu hv => minus dec v u hv hu)
  case pos =>
    simp [h]
    rcases S.oriented i hi with inc|dec
    · exact Or.inl (plus inc)
    · exact Or.inr (minus dec)
end Strip

namespace Pending
variable (H : Pending D m L) [Std.IsLinearOrder U] [Std.IsLinearOrder Y]

/-- Both recovered coordinates have the same order, even when both
decrease, when the witness strip is traversed backwards or when one
of the ranges is a singleton. -/
theorem same_order (s : Signature m N) (j : Fin m)
    (eq : (s j false).1 = (s j true).1) (opp : (s j true).2 = !(s j false).2)
    (σ : PortSigns P) (links : ((L j.val).rows (s j false).1).SignedBy σ)
    (pair : H.pair.SignedBy σ) (x y : D) (hx : H.cell s x) (hy : H.cell s y) :
    H.coordinate j false x hx ≤ H.coordinate j false y hy ↔
    H.coordinate j true x hx ≤ H.coordinate j true y hy := by
  let S := (L j.val).rows (s j false).1
  let r := (s j false).2
  have first (z : D) (hz : H.cell s z) :
      S.dom (H.coordinate j false z hz) ∧
      S.tip r (H.coordinate j false z hz) = H.pair.tip false z := by
    have t := Classical.choose_spec (H.incident hz j false)
    exact ⟨t.1,t.2.1⟩
  have last (z : D) (hz : H.cell s z) :
      S.dom (H.coordinate j true z hz) ∧
      S.tip (!r) (H.coordinate j true z hz) = H.pair.tip true z := by
    have t : ((L j.val).rows (s j true).1).dom (H.coordinate j true z hz) ∧
        ((L j.val).rows (s j true).1).tip (s j true).2 (H.coordinate j true z hz) =
        H.pair.tip true z := by
      have e := Classical.choose_spec (H.incident hz j true)
      exact ⟨e.1,e.2.1⟩
    rw [← eq,opp] at t
    exact t
  have aligned (a b : D) (ha : H.cell s a) (hb : H.cell s b) :
      σ.before (S.tip r (H.coordinate j false a ha)) (S.tip r (H.coordinate j false b hb)) ↔
      σ.before (S.tip r (H.coordinate j true a ha)) (S.tip r (H.coordinate j true b hb)) := by
    rw [(first a ha).2,(first b hb).2,pair a b ha.1 hb.1,
        ← (last a ha).2,← (last b hb).2]
    exact (S.tip_order σ links r _ _ (last a ha).1 (last b hb).1).symm
  rcases S.tip_orientation σ r with inc|dec
  · exact ((inc _ _ (first x hx).1 (first y hy).1).symm.trans (aligned x y hx hy)).trans
      (inc _ _ (last x hx).1 (last y hy).1)
  · exact ((dec _ _ (first y hy).1 (first x hx).1).symm.trans (aligned y x hy hx)).trans
      (dec _ _ (last y hy).1 (last x hx).1)

end Pending
end MISR.Walk.Overlay
