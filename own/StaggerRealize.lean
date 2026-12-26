module
public import StaggerSystem
public import StaggerLoop
public import PathRead

/-! # Physical realization on the installed cyclic strip

Each orbit point has one installed parameter, the address on leg false
of the witness. Each part is literally the oriented row word there.
Consecutive parts are joined by the actual new matching in that strip.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
open Marked Opened Lean.Grind

variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
    (R : Round B) (a : Label J m N)
    [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]
    {j : Fin m} (A : Charts (B.pending a.1) a.2 j) (c : Complete X)
    (ts : List {t // (B.pending a.1).cell a.2 t}) (res : Fin m)
    (hA : B.batch a = A.batch c ts res) {k : Fin m}
    (Q : Opened.Run (R.system a A c ts res hA)) (perm : Q.permits k.val)

include perm in
theorem realize_part (i : Nat) (hi : i ≤ Q.n) :
    let T := R.primitive k a
    let t := A.conflict.addr false (Q.point i)
    let r := legAt (a.2 k false).2
      (legAt ((R.openedBlocks a A c ts res hA).start Q.b) Q.rev)
    T.dom t ∧ T.tip r t = Q.entry i ∧ T.tip (!r) t = Q.exit i ∧
      outward (matchOf R.next) (T.entry t) T.d r = Q.part i := by
  intro T t r
  have hk := (R.permit_max a A c ts res hA Q perm).1
  let D := R.openedBlocks a A c ts res hA
  have own : (A.candidates c ts res).carrier Q.b.val (Q.point i) :=
    ⟨Q.cell i,Q.valid hi,Q.owned i⟩
  have hu := Q.b.property _ own
  have ht : (B.pending a.1).cell a.2 t := A.conflict.inside hu false
  have dom : T.dom t := by
    apply (R.primitive_dom k hk t).mpr
    rw [hA,A.batch_reserve c ts res false ht,A.conflict.recover hu false]
    exact (A.U_moving c ts res ⟨Q.b.val,own⟩).mpr ⟨Q.b.val,Q.b.property,own⟩
  have pin (v : Bool) : T.tip (legAt (a.2 k false).2 (legAt (D.start Q.b) v)) t =
      D.pin Q.b v (Q.point i) := by
    let b := legAt (D.start Q.b) v
    have g := hk.agree (A.conflict.rechart_mem hk hu) b
    rw [A.conflict.rechart_addr hk hu b] at g
    change ((L k.val).rows (a.2 k false).1).tip (legAt (a.2 k false).2 b)
      ((B.pending a.1).rowEval a.2 k false t) = _
    rw [(B.pending a.1).rowEval_eq k false ht]
    exact g.symm
  have start : T.tip r t = Q.entry i := pin Q.rev
  have finish : T.tip (!r) t = Q.exit i := by
    have z : (!r) = legAt (a.2 k false).2 (legAt (D.start Q.b) (!Q.rev)) := by
      unfold r
      change (!legAt (a.2 k false).2 (legAt (D.start Q.b) Q.rev)) = _
      cases Q.rev <;> cases D.start Q.b <;> simp [legAt]
    rw [z]
    exact pin (!Q.rev)
  refine ⟨dom,start,finish,?_⟩
  have eq : T.d = D.atlas.d Q.b := by
    change span a.2 false k L = span a.2 false j L
    exact Nat.le_antisymm
      (((B.pending a.1).best_iff ht false j).mp (A.conflict.best_at ht false) k)
      (((B.pending a.1).best_iff ht false k).mp (hk.best_at ht false) j)
  have links : T.Linked mate :=
    (R.chart k (.inl a) false).single_linked (R.region_convex k (.inl a))
      (R.cyclic k (.inl a)) ((L k.val).links _)
  have walk := outward_follows (M:=matchOf mate) flip_flip (links _ dom) r
  rw [← T.tip_eq mate t r,start] at walk
  obtain ⟨len,_,old,last,free,_⟩ := Q.data i hi
  rw [← last] at free
  exact TerminalTrace.stopped_eq old walk free (by rw [len,outward_length,eq]; exact Nat.le_refl _)

include perm in
theorem realize_jump (i : Nat) (hi : i < Q.n) :
    let T := R.primitive k a
    let t := A.conflict.addr false (Q.point i)
    let u := A.conflict.addr false (Q.point (i+1))
    let r := legAt (a.2 k false).2
      (legAt ((R.openedBlocks a A c ts res hA).start Q.b) Q.rev)
    T.cyclic = true ∧ T.dom t ∧ T.dom u ∧
      Q.jump i = (T.tip (!r) t,T.tip r u) ∧ R.next (T.tip (!r) t) = some (T.tip r u) := by
  intro T t u r
  obtain ⟨hk,ok⟩ := R.permit_max a A c ts res hA Q perm
  obtain ⟨ht,_,p,_⟩ := R.realize_part a A c ts res hA Q perm i (Nat.le_of_lt hi)
  obtain ⟨hu,q,_⟩ := R.realize_part a A c ts res hA Q perm (i+1) hi
  refine ⟨(R.primitive_cyclic k hk).mpr ok,ht,hu,?_,?_⟩
  · exact Prod.ext p.symm q.symm
  · rw [p,q]
    exact R.added ((R.flag_iff _ _).mp (Q.flagged i hi))

private theorem chain_edge {C : Type} {part : Nat → Word C} {jump : Nat → C × C}
    {s n : Nat} {e : C × C} (he : e ∈ chain part jump s n) :
    (∃ i, s ≤ i ∧ i ≤ s+n ∧ e ∈ part i) ∨ (∃ i, s ≤ i ∧ i < s+n ∧ e = jump i) := by
  induction n generalizing s with
  | zero => exact .inl ⟨s,by omega,by omega,he⟩
  | succ n ih =>
    rw [chain,List.mem_append,List.mem_cons] at he
    rcases he with h|h|h
    · exact .inl ⟨s,by omega,by omega,h⟩
    · exact .inr ⟨s,by omega,by omega,h⟩
    · rcases ih h with ⟨i,_,_,h⟩|⟨i,_,_,h⟩
      · exact .inl ⟨i,by omega,by omega,h⟩
      · exact .inr ⟨i,by omega,by omega,h⟩

omit [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X] in
private theorem row_touches (T : Strip X P X) {t : X} (dom : T.dom t) (r : Bool)
    {e : Copy P X × Copy P X} (h : e ∈ outward (matchOf mate) (T.entry t) T.d r) :
    T.touches e.1 ∧ T.touches e.2 := by
  cases r with
  | false =>
    change e ∈ rowWord (matchOf mate) (T.entry t) T.d at h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have lt := List.mem_range.mp hi
    exact ⟨⟨i,t,Nat.le_of_lt lt,dom,rfl⟩,⟨i+1,t,lt,dom,rfl⟩⟩
  | true =>
    change e ∈ back (rowWord (matchOf mate) (T.entry t) T.d) at h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hf)
    have lt := List.mem_range.mp hi
    exact ⟨⟨i+1,t,lt,dom,rfl⟩,⟨i,t,Nat.le_of_lt lt,dom,rfl⟩⟩

omit [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X] in
private theorem end_touches (T : Strip X P X) {t : X} (dom : T.dom t) (r : Bool) :
    T.touches (T.tip r t) :=
  ⟨T.lastRow r,t,T.last_le r,dom,rfl⟩

include perm in
/-- Even a zero-return run lies on the actual new cyclic list. Every
non-return is an old primitive edge on a path in the witnessing version. -/
theorem realize :
    Switches flip Q.path ∧ ∀ e ∈ Q.path,
      (R.primitive k a).touches e.1 ∧ (R.primitive k a).touches e.2 ∧
      (R.flag e = false → (L k.val).Primitive e.1 e.2 ∧
        (L k.val).pathOnly e.1.1 ∧ (L k.val).pathOnly e.2.1) := by
  refine ⟨Q.path_switches,?_⟩
  intro e he
  let T := R.primitive k a
  let r := legAt (a.2 k false).2 (legAt ((R.openedBlocks a A c ts res hA).start Q.b) Q.rev)
  rcases chain_edge (part:=Q.part) (jump:=Q.jump) (s:=0) (n:=Q.n) he with
    ⟨i,_,hi,mem⟩|⟨i,_,hi,eq⟩
  · let t := A.conflict.addr false (Q.point i)
    obtain ⟨dom,_,_,word⟩ := R.realize_part a A c ts res hA Q perm i (by omega)
    have touches := row_touches (mate:=R.next) T (t:=t) dom r (e:=e) (by rw [word]; exact mem)
    refine ⟨touches.1,touches.2,fun _ => ?_⟩
    have old : (L k.val).pathOffer (Q.part i) := by
      let w : B.Work := .inl a
      refine ⟨idx k w false,((R.sub k w t dom).2 k false).1,_,(R.chart k w false).inside t dom,
        r,[],[],?_⟩
      rw [List.append_nil,List.nil_append]
      exact word
    exact ((L k.val).path_read old).2 e mem
  · have lim : i < Q.n := by omega
    obtain ⟨_,ht,hu,jump,_⟩ := R.realize_jump a A c ts res hA Q perm i lim
    refine ⟨?_,?_,?_⟩
    · rw [eq,jump]
      exact end_touches T ht (!r)
    · rw [eq,jump]
      exact end_touches T hu r
    · rw [eq,Q.flagged i lim]
      exact fun h => False.elim (Bool.noConfusion h)

end MISR.Walk.Overlay.Plan.Round
