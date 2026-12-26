module
public import Splice

/-! # Exact row ownership within one primitive output list

The row map of an output strip is bijective onto a disjoint union of
one or two sets of row indices. Its validity is independent of the
parameter. In particular it does not need any cut in a neighboring list.
-/
@[expose] public section
namespace MISR.Walk.Overlay

variable {X P : Type} [LE X] {N : Nat} {mate : Copy P X → Option (Copy P X)}

structure Parts (L : Layer X P X N mate) (D : X → Prop) (two : Bool)
    (idx : Bool → Fin N) (u : Bool → X → X) (cyc : Bool) (M : Copy P X → Option (Copy P X)) where
  strip : Strip X P X
  dom : strip.dom = D
  flag : strip.cyclic = cyc
  linked : strip.Linked M
  side : Nat → Bool
  row : Nat → Nat
  valid : ∀ i, i ≤ strip.d → (side i = false ∨ two = true) ∧ row i ≤ (L.rows (idx (side i))).d
  vertex : ∀ t i, i ≤ strip.d →
    (strip.entry t i).1 = ((L.rows (idx (side i))).entry (u (side i) t) (row i)).1
  inj : ∀ i j, i ≤ strip.d → j ≤ strip.d → side i = side j → row i = row j → i = j
  onto : ∀ r, (r = false ∨ two = true) → ∀ n, n ≤ (L.rows (idx r)).d →
    ∃ i, i ≤ strip.d ∧ side i = r ∧ row i = n

namespace Parts
variable [Std.IsLinearOrder X]

def build (L : Layer X P X N mate) (D : X → Prop) (two : Bool) (idx : Bool → Fin N)
    (cyc : Bool) (M : Copy P X → Option (Copy P X))
    (chart : ∀ r, Strip.Chart (L.rows (idx r)) D) (conv : ConvexI D) (s : Bool → Bool)
    (links : ∀ r, (L.rows (idx r)).Linked M)
    (cross : two = true → ∀ t, D t →
      M ((L.rows (idx false)).tip (s false) ((chart false).toOld t)) =
        some ((L.rows (idx true)).tip (s true) ((chart true).toOld t)) ∧
      M ((L.rows (idx true)).tip (s true) ((chart true).toOld t)) =
        some ((L.rows (idx false)).tip (s false) ((chart false).toOld t)))
    (path : two = true → cyc = false) :
    Parts L D two idx (fun r => (chart r).toOld) cyc M := by
  cases two with
  | false =>
    refine ⟨(chart false).single conv cyc, rfl, rfl,
      (chart false).single_linked conv cyc (links false), fun _ => false, id, ?_, ?_, ?_, ?_⟩
    · exact fun _ h => ⟨Or.inl rfl,h⟩
    · exact fun _ _ _ => rfl
    · exact fun _ _ _ _ _ h => h
    · rintro r (rfl|h) n hn
      · exact ⟨n,hn,rfl,rfl⟩
      · contradiction
  | true =>
    let a := L.rows (idx false)
    let b := L.rows (idx true)
    refine ⟨(chart false).join (chart true) conv (s false) (s true), rfl, (path rfl).symm,
      (chart false).join_linked (chart true) conv (s false) (s true)
        (links false) (links true) (cross rfl), a.joinSide, a.joinRow b (s false) (s true),
        ?_, ?_, ?_, ?_⟩
    · intro i hi
      have le := a.join_le b (s false) (s true) hi
      refine ⟨Or.inr rfl,?_⟩
      cases h : a.joinSide i <;> rw [h] at le <;> exact le
    · intro t i _
      have e := (chart false).join_vertex (chart true) conv (s false) (s true) t i
      rw [e]
      dsimp only [a,b]
      cases (L.rows (idx false)).joinSide i <;> rfl
    · exact fun _ _ hi hj same row => a.join_inj b (s false) (s true) hi hj same row
    · intro r _ n hn
      exact a.join_onto b (s false) (s true) r n (by cases r <;> exact hn)

end Parts
end MISR.Walk.Overlay
