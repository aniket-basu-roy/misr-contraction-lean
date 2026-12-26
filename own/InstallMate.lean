module
public import InstallBase
public import InstallInteriorRange

/-!
# The updated common physical matching

All versions use subfamilies of one extension of the old matching.
An omitted link can therefore be present in the common matching but
absent from a particular path list. Every point of a losing restriction
remains free, regardless of subdivisions in the layers.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] [Std.IsLinearOrder X] {m N : Nat}
    {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
    (R : Round B) {a : Label J m N} {t : X} {z w u : Copy P X}

theorem resolved_cell (h : R.Resolved a t) : (B.pending a.1).cell a.2 t := by
  rcases h with h|⟨q,rfl,hq,_⟩
  · exact ((B.batch a).closed false t (h false)).1
  · exact (Point.origin (B:=B) ⟨q.1,t,hq.1⟩).1

theorem adds_free (h : R.Adds z w) : mate z = none := by
  obtain ⟨a,x,r,h,rfl,_⟩ := h
  exact (B.pending a.1).free x (R.resolved_cell h).1 r

theorem adds_symm (h : R.Adds z w) : R.Adds w z := by
  obtain ⟨a,x,r,h,rfl,rfl⟩ := h
  exact ⟨a,x,!r,h,rfl,by rw [Bool.not_not]⟩

theorem adds_unique (h : R.Adds z w) (g : R.Adds z u) : w = u := by
  obtain ⟨a,x,r,h,rfl,rfl⟩ := h
  obtain ⟨b,y,q,g,e,rfl⟩ := g
  obtain ⟨rfl,rfl,rfl⟩ :=
    B.identify (a:=b) (b:=a) (R.resolved_cell g) (R.resolved_cell h) e
  rfl

theorem adds_ne (h : R.Adds z w) : z ≠ w := by
  obtain ⟨a,x,r,h,rfl,rfl⟩ := h
  intro e
  have f := R.resolved_cell h
  have bad := (B.identify (a:=a) (b:=a) f f e).2.1
  cases r <;> contradiction

noncomputable def next (z : Copy P X) : Option (Copy P X) := by
  classical
  exact if h : ∃ w, R.Adds z w then some (Classical.choose h) else mate z

theorem old (h : mate z = some w) : R.next z = some w := by
  classical
  have no : ¬ ∃ u, R.Adds z u := by
    rintro ⟨u,g⟩
    rw [R.adds_free g] at h
    contradiction
  unfold Round.next
  rw [dite_eq_right no]
  exact h

theorem added (h : R.Adds z w) : R.next z = some w := by
  classical
  have yes : ∃ u, R.Adds z u := ⟨w,h⟩
  unfold Round.next
  rw [dite_eq_left yes]
  exact congrArg some (R.adds_unique (Classical.choose_spec yes) h)

theorem next_iff : R.next z = some w ↔ mate z = some w ∨ R.Adds z w := by
  constructor
  · intro h
    unfold Round.next at h
    split at h
    · next yes =>
      exact Or.inr ((Option.some.inj h) ▸ Classical.choose_spec yes)
    · exact Or.inl h
  · exact fun h => h.elim R.old R.added

theorem preserves_matching
    (symm : ∀ z w, mate z = some w → mate w = some z)
    (loopless : ∀ z, mate z ≠ some z) :
    (∀ z w, R.next z = some w → R.next w = some z) ∧
    (∀ z, R.next z ≠ some z) := by
  constructor
  · intro v e h
    rcases R.next_iff.mp h with h|h
    · exact R.old (symm v e h)
    · exact R.added (R.adds_symm h)
  · intro v h
    rcases R.next_iff.mp h with h|h
    · exact loopless v h
    · exact R.adds_ne h rfl

theorem lost_unresolved {q : B.Key} (h : R.D.cell q t) (lose : ¬ R.D.Accept R.π q) :
    ¬ R.Resolved q.1.parent t := by
  let p : B.Point := ⟨q.1,t,h.1⟩
  rintro (g|⟨e,eq,he,accept⟩)
  · exact (p.origin.2 false).2 (g false)
  · let d : B.Point := ⟨e.1,t,he.1⟩
    have f : p.tip false = d.tip false := by
      rw [(p.origin.2 false).1,(d.origin.2 false).1]
      change (B.pending q.1.parent.1).pair.tip false t =
        (B.pending e.1.parent.1).pair.tip false t
      rw [eq]
    have same := R.D.piece_unique (k:=q) (h:=e) (r:=false) (s:=false) (t:=t) (u:=t)
      h he f
    exact lose (same.1.symm ▸ accept)

theorem lost_free {q : B.Key} (h : R.D.cell q t) (lose : ¬ R.D.Accept R.π q)
    (r : Bool) : R.next (q.1.piece.pair.tip r t) = none := by
  let p : B.Point := ⟨q.1,t,h.1⟩
  change R.next (p.tip r) = none
  cases f : R.next (p.tip r) with
  | none => rfl
  | some v =>
    rcases R.next_iff.mp f with g|⟨a,x,b,g,e,_⟩
    · rw [p.free r] at g
      contradiction
    · have same := B.identify (a:=a) (b:=p.atom.parent) (R.resolved_cell g)
        p.origin.1 (e.trans (p.origin.2 r).1)
      rw [same.1,same.2.2] at g
      exact False.elim (R.lost_unresolved h lose g)

end MISR.Walk.Overlay.Plan.Round

