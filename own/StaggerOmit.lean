module
public import StaggerFlag
public import PathRead

/-!
# Omission at both endpoints of each newly installed link

An interior link uses the same distinguished maximizer at both ends.
For a decision link the two maximizers may differ. In each case the
proof excludes every occurrence, including those in reversed words.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
    (R : Round B) [Std.IsLinearOrder X] (W : Permissions J X P m N)
    {M : Nat} (out : Nat → Layer X P X M R.next) (h : R.Packed W out)

private theorem omit_from_best {e : Copy P X × Copy P X} {H : Pending X m L}
    {t : X} {s : Bool} {k : Fin m} (win : H.best t s k)
    (path : ¬ (out k.val).Primitive e.1 e.2)
    (loop : ∀ w, (out k.val).loopOffer w → e ∈ w → False) :
    Omission m (oldOffers L) (oldOffers out) (matchOf mate) e (H.pair.tip s t) := by
  obtain ⟨u,off,walk,bound⟩ := win
  refine ⟨k.val,u,k.isLt,off,walk,?_,bound⟩
  intro x y offered
  have he : e ∈ x ++ e :: y := by simp
  rcases offered with empty|part|closed
  · rw [empty] at he
    contradiction
  · exact path (((out k.val).path_read part).2 e he).1
  · exact loop _ closed he

private theorem canonical_primitive {A : Layer X P X M R.next}
    {f : Bool → Copy P X} {r : Bool} (g : A.Primitive (f r) (f (!r))) :
    A.Primitive (f false) (f true) := by
  cases r
  · exact g
  · exact g.reverse

include h in
theorem omissions
    (NoReturn : ∀ (k : Fin m) (w : Word (Copy P X)), (out k.val).loopOffer w → ∀ e ∈ w, R.flag e = true →
      ∃ (a : Label J m N) (t : X) (r : Bool), Both (B:=B) a t ∧
        (B.pending a.1).pair.tip r t = e.1 ∧ (B.pending a.1).pair.tip (!r) t = e.2 ∧
        R.omitIndex a ≠ k)
    (e : Copy P X × Copy P X) (flagged : R.flag e = true) :
    Omission m (oldOffers L) (oldOffers out) (matchOf mate) e e.1 ∧
    Omission m (oldOffers L) (oldOffers out) (matchOf mate) e e.2 := by
  obtain ⟨a,t,r,act,src,dst⟩ := (R.flag_iff e.1 e.2).mp flagged
  have loops (k : Fin m) (w : Word (Copy P X)) (hw : (out k.val).loopOffer w)
      (he : e ∈ w) : Both (B:=B) a t ∧ R.omitIndex a ≠ k := by
    obtain ⟨b,u,q,both,eq,_,ne⟩ := NoReturn k w hw e he flagged
    obtain ⟨rfl,_,rfl⟩ := B.identify (a:=b) (b:=a) (R.resolved_cell (.inl both))
      (R.resolved_cell act) (eq.trans src.symm)
    exact ⟨both,ne⟩
  have primitive (k : Fin m) (g : (out k.val).Primitive e.1 e.2) :
      (out k.val).Primitive ((B.pending a.1).pair.tip false t)
        ((B.pending a.1).pair.tip true t) := by
    rw [← src,← dst] at g
    exact canonical_primitive R (f:=fun s => (B.pending a.1).pair.tip s t) (r:=r) g
  suffices sides : ∀ s, Omission m (oldOffers L) (oldOffers out) (matchOf mate) e
      ((B.pending a.1).pair.tip s t) by
    rw [← src,← dst]
    exact ⟨sides r,sides (!r)⟩
  intro s
  rcases act with both|⟨q,rfl,cell,_⟩
  · obtain ⟨internal,win,_⟩ := R.omitted a s t (both s)
    refine omit_from_best R out win ?_ ?_
    · intro g
      exact (R.after_interior W out h _ both).mp (primitive _ g) internal
    · intro w hw he
      exact (loops _ w hw he).2 rfl
  · let p : B.Point := ⟨q.1,t,cell.1⟩
    have origin (b : Bool) : q.1.piece.pair.tip b t =
        (B.pending q.1.parent.1).pair.tip b t := (p.origin.2 b).1
    rw [← origin s]
    refine omit_from_best R out (R.D.omission cell s).1 ?_ ?_
    · intro g
      have pair := primitive _ g
      rw [← origin false,← origin true] at pair
      exact ((R.after_decision W out h _ cell).mp pair).2 s rfl
    · intro w hw he
      exact (p.origin.2 s).2 ((loops _ w hw he).1 s)

end MISR.Walk.Overlay.Plan.Round
