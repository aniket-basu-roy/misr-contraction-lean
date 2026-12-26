module
public import PathRead

/-!
# The simultaneous bound with arbitrary inherited cyclic permissions

For a single new link the prefix argument is local to its two incident
old paths. In a maximizing version, even a nonempty word starting at
one of these ports cannot come from an inherited cycle. Cyclic words
away from the two ports need no closure property.
-/
@[expose] public section
namespace MISR.Walk.Overlay

variable {X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate}

/-- Local prefix closure at any path-only starting vertex. The empty
prefix is always offered, whether or not any strip is live. -/
theorem Layer.path_prefix (G : Layer X P X N mate)
    {t : Copy P X} {u v : Word (Copy P X)} (path : G.pathOnly t.1)
    (off : G.offer (u ++ v)) (walk : Follows (matchOf mate) t (u ++ v)) :
    G.offer u := by
  cases u with
  | nil => exact .inl rfl
  | cons e u =>
    rw [List.cons_append] at walk
    rcases off with empty|⟨i,noncyc,x,live,r,a,b,eq⟩|⟨i,cyc,_,inside⟩
    · rw [List.cons_append] at empty
      contradiction
    · exact .inr (.inl ⟨i,noncyc,x,live,r,a,v ++ b,by rw [eq,List.append_assoc (e :: u)]⟩)
    · obtain ⟨j,x,h⟩ := (inside e (by simp)).1
      have start : e.1.1 = t.1 := by rw [walk.1]; rfl
      rw [start] at h
      rw [path i j x h] at cyc
      contradiction

/-- Only the omitting version is added to the witnesses on this side.
Its longest word has the desired prefix by determinism of the old
matching. -/
theorem path_side_bound (hi : Invariant m (oldOffers L))
    {R : Versions m} {t : Copy P X} {u : Word (Copy P X)}
    (path : ∀ j, j < m → (L j).pathOnly t.1)
    (h : Side (oldOffers L) (matchOf mate) R t u) :
    R.size + 1 ≤ m ∧ u.length + 1 ≤ 2 ^ (m - (R.size + 1)) := by
  obtain ⟨hr,hu,j,v,hj,hout,hv,hf,hl⟩ := h
  obtain ⟨tail,rfl⟩ := common_prefix hu hf hl
  let S := R.extend j hj hout
  have hs : Shared (oldOffers L) S u := by
    intro i hidx
    change i < R.size + 1 at hidx
    cases i with
    | zero => exact (L j).path_prefix (path j hj) hv hf
    | succ i =>
      change oldOffers L (if i.succ = 0 then j else R.atIdx (i.succ - 1)) u
      simpa using hr i (by omega)
  exact ⟨S.size_le,hi S u (Nat.zero_lt_succ _) hs⟩

/-- The local round obligations imply the simultaneous invariant under
path-only incidence at each flagged endpoint, with no global prefix
closure assumption on old permissions. -/
theorem stagger_invariant {B' : Offers (Copy P X)}
    (hi : Invariant m (oldOffers L)) (F : Classifier (Copy P X))
    (unchanged : ∀ j, j < m → ∀ w, B' j w → hits F w = 0 → oldOffers L j w)
    (omitLeft : ∀ e, F e = true → Omission m (oldOffers L) B' (matchOf mate) e e.1)
    (omitRight : ∀ e, F e = true → Omission m (oldOffers L) B' (matchOf mate) e e.2)
    (split : ∀ j, j < m → ∀ x e y, B' j (x ++ e :: y) →
      hits F x = 0 → F e = true → hits F y = 0 →
        oldOffers L j (back x) ∧ Follows (matchOf mate) e.1 (back x) ∧
        oldOffers L j y ∧ Follows (matchOf mate) e.2 y)
    (block : ∀ j, j < m → ∀ w, B' j w → 2 ≤ hits F w → BlockData m (oldOffers L) B' F w)
    (pathOmit : ∀ e, F e = true → ∀ r : Bool, ∀ j, j < m →
      (L j).pathOnly (if r then e.1 else e.2).1) :
    Invariant m B' := by
  intro R w hr hs
  by_cases h0 : hits F w = 0
  · exact hi R w hr (fun i h => unchanged _ (R.valid i h) w (hs i h) h0)
  by_cases h2 : 2 ≤ hits F w
  · exact circuit_bound hi hr hs ((block _ (R.valid 0 hr) w (hs 0 hr) h2).circuit hs h2)
  obtain ⟨x,e,y,eq,hx,he,count⟩ := first_hit (show 0 < hits F w by omega)
  have hy : hits F y = 0 := by omega
  rw [eq] at hs ⊢
  have parts := fun i h => split _ (R.valid i h) x e y (hs i h) hx he hy
  have pivot := parts 0 hr
  have left := (omitLeft e he).side hr hs (fun i h => (parts i h).1) pivot.2.1
  have right := (omitRight e he).side hr hs (fun i h => (parts i h).2.2.1) pivot.2.2.2
  obtain ⟨room,a⟩ := path_side_bound hi (t:=e.1) (pathOmit e he true) left
  have b := (path_side_bound hi (t:=e.2) (pathOmit e he false) right).2
  have sub : m - R.size = (m - (R.size + 1)) + 1 := by omega
  rw [back_length] at a
  rw [List.length_append,List.length_cons,sub,Nat.pow_succ]
  omega

end MISR.Walk.Overlay
