module
public import SpliceParts

/-! # Exact undirected edges of a primitive splice

The adjacencies are between physical copies, including their ports.
No cyclic return is counted as a primitive edge.
-/
@[expose] public section
namespace MISR.Walk.Overlay
variable {X P : Type} [LE X] {N : Nat} {mate : Copy P X → Option (Copy P X)}

def Unordered {C : Type} (z w a b : C) := (z = a ∧ w = b) ∨ (z = b ∧ w = a)

theorem unordered_swap {C : Type} (z w a b : C) :
    Unordered z w a b ↔ Unordered z w b a := or_comm

namespace Strip
variable (s : Strip X P X)

def Adj (x : X) (z w : Copy P X) :=
  ∃ i, i < s.d ∧ Unordered z w (flip (s.entry x i)) (s.entry x (i+1))

def OrAdj (rev : Bool) (x : X) (z w : Copy P X) :=
  ∃ i, i < s.d ∧ Unordered z w (flip (s.orientedEntry rev x i)) (s.orientedEntry rev x (i+1))

theorem orAdj_iff (rev : Bool) (x : X) (z w : Copy P X) :
    s.OrAdj rev x z w ↔ s.Adj x z w := by
  cases rev with
  | false => exact Iff.rfl
  | true =>
    unfold OrAdj
    simp only [orientedEntry,ite_true,flip_flip]
    constructor
    · rintro ⟨i,hi,h⟩
      refine ⟨s.d-(i+1),by omega,?_⟩
      rw [show s.d-(i+1)+1 = s.d-i by omega,unordered_swap]
      exact h
    · rintro ⟨i,hi,h⟩
      refine ⟨s.d-(i+1),by omega,?_⟩
      rw [show s.d-(s.d-(i+1)) = i+1 by omega,
          show s.d-(s.d-(i+1)+1) = i by omega,unordered_swap]
      exact h

namespace Chart
variable [Std.IsLinearOrder X] {s q : Strip X P X} {D : X → Prop}
    (a : Chart s D) (b : Chart q D) (cv : ConvexI D)

theorem join_edges (r p : Bool) (t : X) (z w : Copy P X) :
    (a.join b cv r p).Adj t z w ↔
      (s.Adj (a.toOld t) z w ∨ q.Adj (b.toOld t) z w) ∨
      Unordered z w (s.tip r (a.toOld t)) (q.tip p (b.toOld t)) := by
  rw [← s.orAdj_iff (!r),← q.orAdj_iff p]
  constructor
  · rintro ⟨i,hi,h⟩
    change i < s.d+1+q.d at hi
    rcases Nat.lt_trichotomy i s.d with lt|eq|gt
    · rw [a.join_left b cv r p t (Nat.le_of_lt lt),a.join_left b cv r p t (i:=i+1) lt] at h
      exact .inl (.inl ⟨i,lt,h⟩)
    · subst i
      rw [(a.bridge b cv r p t).1,(a.bridge b cv r p t).2] at h
      exact .inr h
    · rw [a.join_right b cv r p t gt,a.join_right b cv r p t (i:=i+1) (by omega),
        show i+1-(s.d+1) = i-(s.d+1)+1 by omega] at h
      exact .inl (.inr ⟨i-(s.d+1),by omega,h⟩)
  · rintro ((⟨i,hi,h⟩|h)|h)
    · refine ⟨i,by change i < s.d+1+q.d; omega,?_⟩
      rw [a.join_left b cv r p t (Nat.le_of_lt hi),a.join_left b cv r p t (i:=i+1) hi]
      exact h
    · obtain ⟨i,hi,h⟩ := h
      refine ⟨s.d+1+i,by change s.d+1+i < s.d+1+q.d; omega,?_⟩
      rw [a.join_right b cv r p t (i:=s.d+1+i) (by omega),
        a.join_right b cv r p t (i:=s.d+1+i+1) (by omega),
        show s.d+1+i-(s.d+1) = i by omega,show s.d+1+i+1-(s.d+1) = i+1 by omega]
      exact h
    · refine ⟨s.d,by change s.d < s.d+1+q.d; omega,?_⟩
      rw [(a.bridge b cv r p t).1,(a.bridge b cv r p t).2]
      exact h

end Chart
end Strip

namespace Parts
variable [Std.IsLinearOrder X]

theorem build_edges (L : Layer X P X N mate) (D : X → Prop) (two : Bool) (idx : Bool → Fin N)
    (cyc : Bool) (M : Copy P X → Option (Copy P X))
    (chart : ∀ r, Strip.Chart (L.rows (idx r)) D) (conv : ConvexI D) (s : Bool → Bool)
    (links : ∀ r, (L.rows (idx r)).Linked M)
    (cross : two = true → ∀ t, D t →
      M ((L.rows (idx false)).tip (s false) ((chart false).toOld t)) =
        some ((L.rows (idx true)).tip (s true) ((chart true).toOld t)) ∧
      M ((L.rows (idx true)).tip (s true) ((chart true).toOld t)) =
        some ((L.rows (idx false)).tip (s false) ((chart false).toOld t)))
    (path : two = true → cyc = false) (t : X) (z w : Copy P X) :
    (build L D two idx cyc M chart conv s links cross path).strip.Adj t z w ↔
      (∃ r, (r = false ∨ two = true) ∧ (L.rows (idx r)).Adj ((chart r).toOld t) z w) ∨
      two = true ∧ Unordered z w
        ((L.rows (idx false)).tip (s false) ((chart false).toOld t))
        ((L.rows (idx true)).tip (s true) ((chart true).toOld t)) := by
  cases two with
  | false =>
    refine ⟨fun h => .inl ⟨false,.inl rfl,h⟩,?_⟩
    rintro (⟨r,hr,h⟩|⟨e,_⟩)
    · obtain rfl := hr.resolve_right Bool.false_ne_true
      exact h
    · contradiction
  | true =>
    apply Iff.trans ((chart false).join_edges (chart true) conv (s false) (s true) t z w)
    constructor
    · rintro ((h|h)|h)
      · exact .inl ⟨false,.inl rfl,h⟩
      · exact .inl ⟨true,.inr rfl,h⟩
      · exact .inr ⟨rfl,h⟩
    · rintro (⟨r,_,h⟩|⟨_,h⟩)
      · cases r
        · exact .inl (.inl h)
        · exact .inl (.inr h)
      · exact .inr h

end Parts
end MISR.Walk.Overlay
