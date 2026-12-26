module
public import InstallTests

/-!
# Reading primitive paths in a layer

A list of successive primitive edges that starts on a noncyclic strip
cannot pass its opposite terminal. This uses uniqueness of row ownership
even if the matching already contains other links at the terminal.
-/
@[expose] public section
namespace MISR.Walk.Overlay

variable {X P : Type} {mate : Copy P X → Option (Copy P X)}

section
variable {C : Type} {opp : C → C}

theorem switches_drop (x y : Word C) (h : Switches opp (x ++ y)) : Switches opp y := by
  induction x with
  | nil => exact h
  | cons a x ih =>
    apply ih
    rw [List.cons_append] at h
    cases hx : x ++ y with
    | nil => trivial
    | cons b z => rw [hx] at h; exact h.2

theorem switches_take (x y : Word C) (h : Switches opp (x ++ y)) : Switches opp x := by
  induction x with
  | nil => trivial
  | cons a x ih =>
    cases x with
    | nil => trivial
    | cons b z =>
      rw [List.cons_append,List.cons_append] at h
      exact ⟨h.1,ih h.2⟩

theorem switches_of_follows {M : Matching C} {t : C} {w : Word C}
    (h : Follows M t w) : Switches M.opp w := by
  induction w generalizing t with
  | nil => trivial
  | cons e w ih =>
    cases w with
    | nil => trivial
    | cons f w => exact ⟨h.2.2.1.symm,ih h.2.2⟩

private theorem switches_of_pairs {w : Word C}
    (h : ∀ x y a b, w = x ++ a :: b :: y → opp a.2 = b.1) : Switches opp w := by
  induction w with
  | nil => trivial
  | cons e w ih =>
    cases w with
    | nil => trivial
    | cons f w =>
      exact ⟨h [] w e f rfl,ih (fun x y a b eq => h (e :: x) y a b (congrArg (e :: ·) eq))⟩

theorem switches_back {w : Word C} (inv : ∀ t, opp (opp t) = t)
    (h : Switches opp w) : Switches opp (back w) := by
  apply switches_of_pairs
  intro x y a b eq
  have rev : w = back y ++ b.swap :: a.swap :: back x := by
    rw [← back_back w,eq]
    simp [back]
  rw [rev] at h
  have p : opp b.1 = a.2 := (switches_drop _ _ h).1
  rw [← p,inv]

private theorem follows_tail {M : Matching C} {e : C × C} {y : Word C}
    (h : Switches M.opp (e :: y)) (hy : ∀ f ∈ y, M.mate f.1 = some f.2) :
    Follows M e.2 y := by
  induction y generalizing e with
  | nil => trivial
  | cons f y ih =>
    exact ⟨h.1.symm,by rw [h.1]; exact hy f (by simp),ih h.2 (fun g hg => hy g (by simp [hg]))⟩

end

/-- The distinguished edge itself requires no old mate. Both sides
follow the matching outwards, even if one side is empty. -/
theorem split_follows {x y : Word (Copy P X)} {e : Copy P X × Copy P X}
    (sw : Switches flip (x ++ e :: y))
    (hx : ∀ f ∈ x, mate f.2 = some f.1)
    (hy : ∀ f ∈ y, mate f.1 = some f.2) :
    Follows (matchOf mate) e.1 (back x) ∧ Follows (matchOf mate) e.2 y := by
  have head := switches_take (opp:=flip) (x ++ [e]) y (by simpa using sw)
  have rev := switches_back flip_flip head
  rw [show back (x ++ [e]) = e.swap :: back x by simp [back]] at rev
  refine ⟨follows_tail (e:=e.swap) rev ?_,follows_tail (e:=e) (switches_drop x _ sw) hy⟩
  intro f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  exact hx g (List.mem_reverse.mp hg)

namespace Layer

variable [LE X] {N : Nat} (G : Layer X P X N mate)

theorem Primitive.reverse {A : Layer X P X N mate} {z v : Copy P X}
    (h : A.Primitive z v) : A.Primitive v z := by
  obtain ⟨s,u,hu,i,hi,eq⟩ := h
  refine ⟨s,u,hu,i,hi,?_⟩
  rcases eq with h|h
  · exact .inr h.symm
  · exact .inl h.symm

/-- Read an arbitrary subword of a noncyclic outward list. -/
theorem path_read {w : Word (Copy P X)} (h : G.pathOffer w) :
    Switches flip w ∧ ∀ e ∈ w, G.Primitive e.1 e.2 ∧ G.pathOnly e.1.1 ∧ G.pathOnly e.2.1 := by
  obtain ⟨s,hs,u,hu,r,x,y,eq⟩ := h
  have sw := switches_of_follows (outward_follows (M:=matchOf mate) flip_flip (G.links s u hu) r)
  rw [eq] at sw
  refine ⟨switches_take w y (switches_drop x _ sw),?_⟩
  intro e he
  have whole : e ∈ outward (matchOf mate) ((G.rows s).entry u) (G.rows s).d r := by
    rw [eq]; simp [he]
  have owner (i : Nat) (hi : i ≤ (G.rows s).d) : G.pathOnly (((G.rows s).entry u i).1) := by
    intro a k t ht
    exact (G.row_unique ht (s:=a) (t:=s) (k:=i) (w:=u) ⟨hi,hu,rfl⟩).1 ▸ hs
  cases r with
  | false =>
    change e ∈ rowWord (matchOf mate) ((G.rows s).entry u) (G.rows s).d at whole
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp whole
    have lt := List.mem_range.mp hi
    exact ⟨⟨s,u,hu,i,lt,.inl ⟨rfl,rfl⟩⟩,owner i (Nat.le_of_lt lt),owner (i+1) lt⟩
  | true =>
    change e ∈ back (rowWord (matchOf mate) ((G.rows s).entry u) (G.rows s).d) at whole
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp whole
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hf)
    have lt := List.mem_range.mp hi
    exact ⟨⟨s,u,hu,i,lt,.inr ⟨rfl,rfl⟩⟩,owner (i+1) lt,owner i (Nat.le_of_lt lt)⟩

/-- An end port cannot be a source of a primitive edge, even if matched
to another copy by a separate return or bridge. -/
theorem tip_excludes_primitive {s : Fin N} {u : X} (hu : (G.rows s).dom u)
    (r : Bool) (v : Copy P X) : ¬ G.Primitive ((G.rows s).tip r u) v := by
  rintro ⟨a,t,ht,i,hi,h⟩
  have tip := G.terminal_row (s:=s) (r:=r) hu
  rcases h with ⟨eq,_⟩|⟨eq,_⟩
  · have src : G.rowAt a i t ((G.rows s).tip r u).1 :=
      ⟨Nat.le_of_lt hi,ht,by rw [eq]; rfl⟩
    obtain ⟨rfl,index,rfl⟩ := G.row_unique tip src
    subst i
    cases r with
    | false => exact (Bool.eq_not_self _).mp (congrArg Prod.snd eq)
    | true => exact Nat.lt_irrefl _ hi
  · have src : G.rowAt a (i+1) t ((G.rows s).tip r u).1 :=
      ⟨hi,ht,congrArg Prod.fst eq.symm⟩
    obtain ⟨rfl,index,rfl⟩ := G.row_unique tip src
    rw [← index] at eq
    cases r with
    | false => exact Nat.succ_ne_zero _ index.symm
    | true => exact (Bool.not_eq_self _).mp (congrArg Prod.snd eq)

private theorem terminal_last {C : Type} (M : Matching C) (t : C)
    (x : Word C) (e : C × C) : terminal M t (x ++ [e]) = M.opp e.2 := by
  induction x generalizing t with
  | nil => rfl
  | cons f x ih => exact ih f.2

/-- The first edge fixes the orientation. Every next primitive is
forced by the matching, and one cannot overrun the end of the list. -/
private theorem recover_tail {s : Fin N} (hs : (G.rows s).cyclic = false)
    {u : X} (hu : (G.rows s).dom u) (r : Bool)
    {e : Copy P X × Copy P X} {w x y : Word (Copy P X)}
    (sw : Switches flip (e :: w)) (step : ∀ f ∈ w, G.Primitive f.1 f.2)
    (eq : outward (matchOf mate) ((G.rows s).entry u) (G.rows s).d r = x ++ e :: y) :
    ∃ z, y = w ++ z := by
  induction w generalizing e x y with
  | nil => exact ⟨y,rfl⟩
  | cons f w ih =>
    have first := step f (by simp)
    cases y with
    | nil =>
      have endpt := outward_terminal (M:=matchOf mate) flip_flip (G.links s u hu) r
      rw [eq,terminal_last,← Strip.tip_eq] at endpt
      have start : f.1 = (G.rows s).tip (!r) u := sw.1.symm.trans endpt
      rw [start] at first
      exact False.elim (G.tip_excludes_primitive hu _ _ first)
    | cons g y =>
      have off : G.pathOffer [e,g] := ⟨s,hs,u,hu,r,x,y,eq⟩
      obtain ⟨pair,edges⟩ := G.path_read off
      have src : f.1 = g.1 := sw.1.symm.trans pair.1
      have used := first.used
      rw [src] at used
      have tgt : f.2 = g.2 := Option.some.inj
        (used.symm.trans (edges g (by simp)).1.used)
      have same : g = f := Prod.ext src.symm tgt.symm
      subst g
      obtain ⟨z,hz⟩ := ih (x:=x ++ [e]) (y:=y) sw.2
        (fun a ha => step a (by simp [ha])) (by simpa using eq)
      exact ⟨z,congrArg (f :: ·) hz⟩

/-- The start vertex alone needs to be path-only. Later vertices
automatically stay on the same strip and at the same parameter. -/
theorem read_path {e : Copy P X × Copy P X} {w : Word (Copy P X)}
    (sw : Switches flip (e :: w)) (step : ∀ f ∈ e :: w, G.Primitive f.1 f.2)
    (start : G.pathOnly e.1.1) : G.pathOffer (e :: w) := by
  obtain ⟨s,u,hu,i,hi,edge⟩ := step e (by simp)
  have place : (G.rows s).cyclic = false ∧
      ∃ r, e ∈ outward (matchOf mate) ((G.rows s).entry u) (G.rows s).d r := by
    rcases edge with ⟨a,b⟩|⟨a,b⟩
    · refine ⟨start s i u ⟨Nat.le_of_lt hi,hu,by rw [a]; rfl⟩,false,?_⟩
      change e ∈ rowWord (matchOf mate) ((G.rows s).entry u) (G.rows s).d
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,Prod.ext a.symm b.symm⟩
    · refine ⟨start s (i+1) u ⟨hi,hu,congrArg Prod.fst a.symm⟩,true,?_⟩
      change e ∈ back (rowWord (matchOf mate) ((G.rows s).entry u) (G.rows s).d)
      refine List.mem_map.mpr ⟨e.swap,List.mem_reverse.mpr ?_,rfl⟩
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,Prod.ext b.symm a.symm⟩
  obtain ⟨hs,r,mem⟩ := place
  obtain ⟨x,y,eq⟩ := List.mem_iff_append.mp mem
  obtain ⟨z,rfl⟩ := G.recover_tail hs hu r sw (fun f hf => step f (by simp [hf])) eq
  exact ⟨s,hs,u,hu,r,x,z,eq⟩

theorem read_offer {w : Word (Copy P X)} (sw : Switches flip w)
    (p : ∀ e ∈ w, G.Primitive e.1 e.2 ∧ G.pathOnly e.1.1) : G.offer w := by
  cases w with
  | nil => exact .inl rfl
  | cons e w => exact .inr (.inl (G.read_path sw (fun f hf => (p f hf).1) (p e (by simp)).2))

end Layer
end MISR.Walk.Overlay
