module
public import EndRank

/-!
# Additive bound for refining disjoint intervals by a monotone rank

On a nonempty interval at least one interval has started. A distinct
interval or a higher rank strictly increases the sum of the two counts.
The proof allows repeated entries in the unsorted list, empty intervals,
and any subset of the occupied pairs.
-/
@[expose] public section
namespace MISR.Walk.Marked

theorem refined_count {X K : Type} [LE X] [LT X] [Std.IsLinearOrder X]
    [Std.LawfulOrderLT X] (l : List K) (D : K → X → Prop)
    (conv : ∀ a, Overlay.ConvexI (D a)) (uniq : ∀ {a b x}, D a x → D b x → a = b)
    (r : X → Nat) (n : Nat) (bound : ∀ x, r x ≤ n)
    (mono : ∀ x y, x ≤ y → r x ≤ r y) (P : K × Nat → Prop)
    (ok : ∀ w, P w → w.1 ∈ l ∧ ∃ x, D w.1 x ∧ r x = w.2) :
    ∃ t : List (K × Nat), t.Nodup ∧ t.length ≤ l.length + n ∧ ∀ w, w ∈ t ↔ P w := by
  classical
  let started := fun (x : X) (a : K) => ∃ z, D a z ∧ z ≤ x
  let test := fun (x : X) (a : K) => decide (started x a)
  let seen := fun x => l.filter (test x)
  let rank := fun x => (seen x).length + r x
  have mem {a : K} {x : X} (h : a ∈ l) (d : D a x) : a ∈ seen x := by
    exact List.mem_filter.mpr ⟨h,decide_eq_true (show started x a from ⟨x,d,Std.le_refl _⟩)⟩
  have sub {x y : X} (xy : x ≤ y) : List.Sublist (seen x) (seen y) := by
    have a : (fun k => test x k && test y k) = test x := by
      funext k
      by_cases h : started x k
      · have j : started y k := by
          obtain ⟨z,d,e⟩ := h
          exact ⟨z,d,Std.le_trans e xy⟩
        simp [test,h,j]
      · simp [test,h]
    have ht := List.filter_sublist (p:=test x) (l:=seen y)
    unfold seen at ht
    rwa [List.filter_filter,a] at ht
  have ordered {x y : X} {a b : K} (xy : x ≤ y)
      (da : D a x) (hb : b ∈ l) (db : D b y) (eq : rank x = rank y) :
      a = b ∧ r x = r y := by
    have inc := sub xy
    have len := inc.length_le
    have step := mono x y xy
    unfold rank at eq
    have same : seen x = seen y := inc.eq_of_length (by omega)
    have h : b ∈ seen x := by rw [same]; exact mem hb db
    have vis : started x b := of_decide_eq_true (List.mem_filter.mp h).2
    obtain ⟨z,dz,zx⟩ := vis
    exact ⟨uniq da (conv b dz db zx xy),by omega⟩
  let admits := fun (i : Nat) (w : K × Nat) =>
    P w ∧ ∃ x, D w.1 x ∧ r x = w.2 ∧ rank x = i+1
  have unique {i : Nat} {w u : K × Nat} (a : admits i w) (b : admits i u) : w = u := by
    obtain ⟨h,x,dx,rx,kx⟩ := a
    obtain ⟨g,y,dy,ry,ky⟩ := b
    have eq := kx.trans ky.symm
    have same : w.1 = u.1 ∧ r x = r y := by
      rcases Std.lt_trichotomy x y with xy|xy|yx
      · exact ordered (Std.le_of_lt xy) dx (ok u g).1 dy eq
      · subst y
        exact ⟨uniq dx dy,rfl⟩
      · have rev := ordered (Std.le_of_lt yx) dy (ok w h).1 dx eq.symm
        exact ⟨rev.1.symm,rev.2.symm⟩
    exact Prod.ext same.1 (rx.symm.trans (same.2.trans ry))
  let lookup := fun (i : Nat) =>
    if h : ∃ w, admits i w then some (Classical.choose h) else none
  let ix := List.range (l.length+n)
  obtain ⟨t,nd,le,occ⟩ := trim (ix.filterMap lookup)
  have cap := List.length_filterMap_le lookup ix
  rw [show ix.length = l.length+n from List.length_range] at cap
  refine ⟨t,nd,Nat.le_trans le cap,fun w => ?_⟩
  rw [occ,List.mem_filterMap]
  constructor
  · rintro ⟨i,_,e⟩
    unfold lookup at e
    split at e
    · next h =>
        have a : admits i w := (Option.some.inj e) ▸ Classical.choose_spec h
        exact a.1
    · contradiction
  · intro h
    obtain ⟨hl,x,dx,rx⟩ := ok w h
    have pos : 0 < (seen x).length := List.length_pos_of_mem (mem hl dx)
    have lim : (seen x).length ≤ l.length := List.length_filter_le _ _
    have top := bound x
    have eq : rank x = rank x - 1 + 1 := by unfold rank; omega
    have lt : rank x - 1 < l.length + n := by unfold rank; omega
    have a : admits (rank x - 1) w := ⟨h,x,dx,rx,eq⟩
    have ex : ∃ u, admits (rank x - 1) u := ⟨w,a⟩
    refine ⟨_,List.mem_range.mpr lt,?_⟩
    unfold lookup
    rw [dite_eq_left ex,unique (Classical.choose_spec ex) a]

end MISR.Walk.Marked
