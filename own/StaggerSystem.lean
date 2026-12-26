module
public import StaggerFlag

/-! # One residue order per returning atom

The same order and omission apply in all kept moving blocks.  The physical
classifier sees precisely the round's new edges, including auxiliary pairs.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
open Marked Opened Lean.Grind

variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
    (R : Round B) (a : Label J m N)

/-- This enumeration depends only on the original atom. -/
noncomputable def winners (B : Plan J X m L) (a : Label J m N) : Versions m :=
  (Opened.enumerate m (fun i => ∃ h : i < m, (B.pending a.1).InternalAt a.2 ⟨i,h⟩)).choose

theorem winners_spec (B : Plan J X m L) (a : Label J m N) (k : Fin m) :
    (∃ i, i < (winners B a).size ∧ (winners B a).atIdx i = k.val) ↔
      (B.pending a.1).InternalAt a.2 k := by
  have h := (Opened.enumerate m (fun i => ∃ h : i < m,
    (B.pending a.1).InternalAt a.2 ⟨i,h⟩)).choose_spec k.val
  exact h.trans ⟨fun ⟨_,_,p⟩ => p,fun p => ⟨k.isLt,k.isLt,p⟩⟩

/-- The default value is irrelevant when there are no reserved ends. -/
noncomputable def skip : Nat := by
  classical
  exact if h : (B.pending a.1).InternalAt a.2 (R.omitIndex a)
    then ((winners_spec B a _).mpr h).choose else 0

theorem skip_spec {r : Bool} {t : X} (h : (B.batch a).reserve r t) :
    R.skip a < (winners B a).size ∧
      (winners B a).atIdx (R.skip a) = (R.omitIndex a).val := by
  have ok := (R.omitted a _ _ h).1
  rw [skip,dite_eq_left ok]
  exact ((winners_spec B a _).mpr ok).choose_spec

variable [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]
    {j : Fin m} (A : Charts (B.pending a.1) a.2 j) (c : Complete X)
    (ts : List {t // (B.pending a.1).cell a.2 t}) (res : Fin m)
    (hA : B.batch a = A.batch c ts res)

include hA in
/-- Recover both reservations directly from adjacency, before defining any
opened system.  The right-moving map can be the inverse map. -/
theorem step_both :
    let C := A.candidates c ts res
    ∀ b, C.keep b → ∀ i u, i+1 < C.width b → (C.grid b).Own i u →
    ∀ y (hy : (B.pending a.1).cell a.2 y),
      (B.pending a.1).coordinate j (!(C.start b)) y hy = u → Both (B:=B) a y := by
  intro C b hb i u hi hu y hy e
  have first : C.carrier b u := ⟨i,Nat.lt_of_succ_lt hi,hu⟩
  have second : C.carrier b ((C.grid b).f u) :=
    ⟨i+1,hi,((C.grid b).own_step i u).mpr hu⟩
  have e' : (B.pending a.1).coordinate j (!(!C.start b)) y hy = (C.grid b).f u := by
    rw [← C.conflict.rho_coordinate (!C.start b) hy,e]
    exact C.extends_on b u ⟨y,hy,e⟩
  intro r
  rw [hA,A.batch_reserve c ts res r hy]
  have alternatives : r = (!C.start b) ∨ r = (!(!C.start b)) := by
    cases r <;> cases C.start b <;> simp
  rcases alternatives with h | h
  · rw [h,e]
    exact (A.U_moving c ts res ⟨b,first⟩).mpr ⟨b,hb,first⟩
  · rw [h,e']
    exact (A.U_moving c ts res ⟨b,second⟩).mpr ⟨b,hb,second⟩

include hA in
theorem flags : (A.candidates c ts res).Flags R.flag where
  distinct r s x y hx hy e := (B.matching a.1 a.1 r s x y hx hy e).2
  old := R.flag_old
  new b hb i u hi hu y hy e := by
    have both := step_both a A c ts res hA b hb i u hi hu y hy e
    exact ⟨(R.flag_iff _ _).mpr ⟨a,y,false,.inl both,rfl,rfl⟩,
           (R.flag_iff _ _).mpr ⟨a,y,true,.inl both,rfl,rfl⟩⟩

noncomputable def openedBlocks := A.opened c ts res (R.flags a A c ts res hA)

/-- At every owned point even a single leg recovers a reservation, including
when no actual pending pair was marked there. -/
theorem pin_address :
    let D := R.openedBlocks a A c ts res hA
    ∀ b i x, i < D.width b → (D.grid b).Own i x → ∀ v,
      let r := legAt (D.start b) v
      let t := D.addr b v x
      ∃ ht : (B.pending a.1).cell a.2 t,
        (B.pending a.1).coordinate j r t ht = x ∧
        (B.batch a).reserve r t ∧ (B.pending a.1).pair.tip r t = D.pin b v x := by
  intro D b i x hi hx v r t
  have carrier : (A.candidates c ts res).carrier b.val x := ⟨i,hi,hx⟩
  have overlap := b.property x carrier
  have ht : (B.pending a.1).cell a.2 t := A.conflict.inside overlap r
  have eq : (B.pending a.1).coordinate j r t ht = x := A.conflict.recover overlap r
  refine ⟨ht,eq,?_,rfl⟩
  rw [hA,A.batch_reserve c ts res r ht,eq]
  exact (A.U_moving c ts res ⟨b.val,carrier⟩).mpr ⟨b.val,b.property,carrier⟩

/-- The first slot can use either leg depending on the component. Its maximum
span is the primitive length and all ties are exactly the internal versions. -/
theorem common_index :
    let D := R.openedBlocks a A c ts res hA
    ∀ b i, (∃ k, k < (winners B a).size ∧ (winners B a).atIdx k = i) ↔
      i < m ∧ D.atlas.span b i = D.atlas.d b := by
  intro D b i
  by_cases hi : i < m
  · let k : Fin m := ⟨i,hi⟩
    let r := legAt (D.start b) false
    have ht : (B.pending a.1).cell a.2 (D.addr b false ((D.grid b).z 0)) :=
      D.inside b 0 _ (D.positive b) ((D.grid b).endpoint 0) false
    have long := ((B.pending a.1).best_iff ht r j).mp (A.conflict.best_at ht r)
    have len : D.atlas.d b = span a.2 r j L := by
      unfold span
      rw [A.conflict.slot r]
      rfl
    have sk : D.atlas.span b i = span a.2 r k L := by
      change (D.place false).length b i = _
      rw [Placement.length,dite_eq_left hi]
      rfl
    rw [sk,len, and_iff_right hi]
    refine (winners_spec B a k).trans ?_
    rw [← A.conflict.best_iff_internal ht r k, (B.pending a.1).best_iff ht r k]
    exact ⟨fun top => Nat.le_antisymm (long k) (top j),fun eq l => eq.symm ▸ long l⟩
  · constructor
    · rintro ⟨k,hk,rfl⟩
      exact False.elim (hi ((winners B a).valid k hk))
    · exact fun h => False.elim (hi h.1)

include hA in
theorem block_skip :
    ∀ _b : {b // (A.candidates c ts res).keep b},
      R.skip a < (winners B a).size ∧
      (winners B a).atIdx (R.skip a) = (R.omitIndex a).val := by
  let D := R.openedBlocks a A c ts res hA
  intro b
  obtain ⟨_,_,p,_⟩ := R.pin_address a A c ts res hA b 0 _ (D.positive b)
    ((D.grid b).endpoint 0) false
  exact R.skip_spec a p

noncomputable def system :=
  let D := R.openedBlocks a A c ts res hA
  { D.atlas.withOrder (fun _ => winners B a) (R.common_index a A c ts res hA) with
    omitted := fun _ => R.skip a
    omit_lt := fun b => (R.block_skip a A c ts res hA b).1 }

theorem permit_max {k : Fin m} (Q : Opened.Run (R.system a A c ts res hA))
    (perm : Q.permits k.val) :
    (B.pending a.1).InternalAt a.2 k ∧ R.omitIndex a ≠ k := by
  obtain ⟨i,hi,eq,ne,_⟩ := perm
  exact ⟨(winners_spec B a k).mp ⟨i,hi,eq⟩,fun e =>
    ne ((winners B a).distinct i (R.skip a) hi (R.block_skip a A c ts res hA Q.b).1
      (eq.trans ((R.block_skip a A c ts res hA Q.b).2.trans (congrArg Fin.val e)).symm))⟩

/-- Consecutive inverse addresses agree in either direction, even when
the point is exactly the first coordinate of its half-open cell. -/
theorem jump_join (Q : Opened.Run (R.system a A c ts res hA))
    (i : Nat) (hi : i < Q.n) :
    let D := R.openedBlocks a A c ts res hA
    D.addr Q.b (!Q.rev) (Q.point i) = D.addr Q.b Q.rev (Q.point (i+1)) := by
  intro D
  have left : Q.cell i < D.width Q.b := Q.valid (Nat.le_of_lt hi)
  have right : Q.cell (i+1) < D.width Q.b := Q.valid (Nat.succ_le_of_lt hi)
  cases e : Q.rev with
  | false =>
    have adj : Q.cell (i+1) = Q.cell i + 1 := by simp [Run.cell,e,Nat.add_assoc]
    have next : Q.point (i+1) = (D.grid Q.b).f (Q.point i) := by
      unfold Run.point
      rw [adj,Grid.orbit]
      rfl
    rw [adj] at right
    rw [next]
    exact D.step _ _ _ right (Q.owned i)
  | true =>
    have adj : Q.cell i = Q.cell (i+1) + 1 := by
      unfold Run.n at hi
      simp only [Run.cell,e,ite_true]
      omega
    have prev : Q.point i = (D.grid Q.b).f (Q.point (i+1)) := by
      unfold Run.point
      rw [adj,Grid.orbit]
      rfl
    rw [adj] at left
    rw [prev]
    exact (D.step _ _ _ left (Q.owned (i+1))).symm

/-- The actual physical jump is the pending pair at a single parameter.
Its two coordinates are exactly the two orbit points, in traversal order.
This uses neither membership in the actual list nor a permission hypothesis. -/
theorem jump_address (Q : Opened.Run (R.system a A c ts res hA))
    (i : Nat) (hi : i < Q.n) :
    ∃ t r, Both (B:=B) a t ∧
      (B.pending a.1).pair.tip r t = (Q.jump i).1 ∧
      (B.pending a.1).pair.tip (!r) t = (Q.jump i).2 ∧
      ∃ ht : (B.pending a.1).cell a.2 t,
        (B.pending a.1).coordinate j r t ht = Q.point i ∧
        (B.pending a.1).coordinate j (!r) t ht = Q.point (i+1) := by
  let D := R.openedBlocks a A c ts res hA
  let r := legAt (D.start Q.b) (!Q.rev)
  let t := D.addr Q.b (!Q.rev) (Q.point i)
  have leg : legAt (D.start Q.b) Q.rev = (!r) := by
    unfold r
    cases Q.rev <;> simp [legAt]
  have first := R.pin_address a A c ts res hA Q.b _ _
    (Q.valid (Nat.le_of_lt hi)) (Q.owned i) (!Q.rev)
  have second := R.pin_address a A c ts res hA Q.b _ _
    (Q.valid (Nat.succ_le_of_lt hi)) (Q.owned (i+1)) Q.rev
  dsimp only at second
  rw [← R.jump_join a A c ts res hA Q i hi,leg] at second
  obtain ⟨ht,c₁,b₁,u₁⟩ := first
  obtain ⟨_,c₂,b₂,u₂⟩ := second
  refine ⟨t,r,?_,u₁,u₂,ht,c₁,c₂⟩
  intro s
  have cases' : s = r ∨ s = (!r) := by cases r <;> cases s <;> simp
  rcases cases' with e|e
  · rw [e]; exact b₁
  · rw [e]; exact b₂

private theorem flagged_chain {C : Type} {F : Classifier C}
    {part : Nat → Word C} {jump : Nat → C × C} {e : C × C}
    {start n : Nat} (he : e ∈ chain part jump start n) (hit : F e = true)
    (old : ∀ i, start ≤ i → i ≤ start+n → hits F (part i) = 0) :
    ∃ i, start ≤ i ∧ i < start+n ∧ jump i = e := by
  have out (i) (lo : start ≤ i) (hi : i ≤ start+n) (h : e ∈ part i) : False := by
    have mem := List.mem_filter.mpr (And.intro h hit)
    rw [List.length_eq_zero_iff.mp ((Phase.filter_hits _ _).trans (old i lo hi))] at mem
    exact List.not_mem_nil mem
  induction n generalizing start with
  | zero => exact (out start (by omega) (by omega) he).elim
  | succ n ih =>
    rw [chain,List.mem_append,List.mem_cons] at he
    rcases he with h|h|h
    · exact (out start (by omega) (by omega) h).elim
    · exact ⟨start,by omega,by omega,h.symm⟩
    · obtain ⟨i,lo,hi,eq⟩ := ih h (fun i _ _ => old i (by omega) (by omega))
        (fun i _ _ => out i (by omega) (by omega))
      exact ⟨i,by omega,by omega,eq⟩

/-- Every flagged edge of any factor is an actual jump of the run. -/
theorem permit_jump (Q : Opened.Run (R.system a A c ts res hA))
    {w : Word (Copy P X)} (sub : Q.contains w)
    {e : Copy P X × Copy P X} (he : e ∈ w) (hit : R.flag e = true) :
    ∃ i, i < Q.n ∧ Q.jump i = e := by
  obtain ⟨x,y,eq⟩ := sub
  have mem : e ∈ Q.path := by
    rw [eq]
    exact List.mem_append_right _ (List.mem_append_left _ he)
  obtain ⟨i,_,lim,h⟩ := flagged_chain (part:=Q.part) (jump:=Q.jump) (start:=0)
    (n:=Q.n) mem hit (fun i _ hi => (Q.data i (by omega)).2.1)
  exact ⟨i,by omega,h⟩

theorem permit_hit (Q : Opened.Run (R.system a A c ts res hA))
    {w : Word (Copy P X)} (sub : Q.contains w)
    {e : Copy P X × Copy P X} (he : e ∈ w) (hit : R.flag e = true) :
    ∃ t r, Both (B:=B) a t ∧ (B.pending a.1).pair.tip r t = e.1 ∧
      (B.pending a.1).pair.tip (!r) t = e.2 := by
  obtain ⟨i,hi,rfl⟩ := R.permit_jump a A c ts res hA Q sub he hit
  obtain ⟨t,r,b,f,g,_⟩ := R.jump_address a A c ts res hA Q i hi
  exact ⟨t,r,b,f,g⟩

end MISR.Walk.Overlay.Plan.Round
