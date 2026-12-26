module
public import EndMissingLocated

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic.EndMissing
open EndFiber
variable {P X : Type} [LE X] {T : Transfer P X} {S : Strip X P X} {V : X → Prop}
    {next : Copy P X → Option (Copy P X)} {p : Bool}

variable {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    [LT X] {L : Nat → Layer X P X N mate}

theorem no_hits {G : Layer X P X N mate} {s : Fin N} {i : Nat}
    {D : Book m i (G.rows s)} {R : ReturnMap X} {r : Bool}
    (graph : D.Graph R r) (miss : Absent T (G.rows s) V p)
    {w : Word (Copy P X)} (h : T.walk (D.Arc V) w) :
    hits (T.painted D.F) w = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro pos
  obtain ⟨x,f,y,e,_,flag,_⟩ := first_hit pos
  obtain ⟨b,arc,a,c⟩ := h.2 f (by rw [e]; simp)
  have old : D.F b = true := (T.paint D.F _ _ _ _ a c).trans flag
  have turn : D.turn b := by
    rcases arc with ⟨t,_,ht,adj⟩|⟨ret,_⟩
    · exact False.elim (Bool.false_ne_true ((D.cold b ⟨t,trivial,ht,adj⟩).symm.trans old))
    · exact ret
  exact no_return graph miss f ⟨b,⟨turn,arc⟩,a,c⟩

namespace Data
variable [Std.IsLinearOrder X] (C : Catalog m L) (T : Transfer P X) (E : C.EventsAt)
    (k : Fin m) (r : Live (L k.val)) (a : X)
    (next : Copy P X → Option (Copy P X))

theorem fromPiece (maps : PanelMaps T ((L k.val).rows r.val) (region C T E k r a))
    (carry : CarriedMate T mate next) :
    Data T ((L k.val).rows r.val) (region C T E k r a) next where
  convex := statusCell.convex _ _ _ _
  inside _ h := (statusCell.point h).2.1
  status _ _ h g := (statusCell.point h).2.2.trans (statusCell.point g).2.2.symm
  geometry := maps.geometry (statusCell.convex _ _ _ _) (fun _ h => (statusCell.point h).2.1)
  links _ _ := carry.links (L k.val) r.val

/-- At a single missing tip it is enough to test presence at the anchor.
The output contains exactly all vertices reachable from either tip. In
particular, if both tips are absent it contains zero end strips. -/
theorem assemble {R : ReturnMap X} {b : Bool} (graph : (C.book k r).Graph R b)
    (live : region C T E k r a a)
    (miss : T.send (((L k.val).rows r.val).tip p a) = none)
    (maps : PanelMaps T ((L k.val).rows r.val) (region C T E k r a))
    (carry : CarriedMate T mate next) :
    let V := region C T E k r a
    let S := (L k.val).rows r.val
    let D := C.book k r
    (∀ f, ¬ T.image (fun e => D.turn e ∧ D.Arc V e) f) ∧
    (∀ w, T.walk (D.Arc V) w → hits (T.painted D.F) w = 0) ∧
    ∃ A : C.Located T E k next, A.key = (r.val,V) ∧
      A.item.size = (if (T.send (S.tip (!p) a)).isSome then 1 else 0) ∧
      ∀ v, A.item.layer.covered v ↔ EndVertex T S V v := by
  intro V S D
  let F := fromPiece C T E k r a next maps carry
  have dead : Absent T S V p := by
    rcases F.tips p with y|n
    · have bad := y _ live
      rw [miss] at bad
      contradiction
    · exact n
  refine ⟨no_return graph dead,fun _ h => no_hits graph dead h,?_⟩
  rcases F.tips (!p) with yes|no
  · have dead' : Absent T S V (!(!p)) := by rw [Bool.not_not]; exact dead
    refine ⟨F.one C T E k r a next yes dead',rfl,?_,F.covered_iff _ _ yes dead'⟩
    have flag : (T.send (S.tip (!p) a)).isSome = true := yes _ live
    rw [flag]
    rfl
  · refine ⟨zero C T E k r a next,rfl,?_,?_⟩
    · have flag : T.send (S.tip (!p) a) = none := no _ live
      rw [flag]
      rfl
    · intro v
      constructor
      · rintro ⟨i,_⟩
        exact Fin.elim0 i
      · rintro ⟨q,x,i,_,hx,_,ok,_⟩
        have both : q = p ∨ q = !p := by cases q <;> cases p <;> decide
        rcases both with e|e
        · rw [e] at ok
          exact False.elim (blocked dead hx i ok)
        · rw [e] at ok
          exact False.elim (blocked no hx i ok)

end Data

end MISR.Walk.Overlay.Cyclic.EndMissing

