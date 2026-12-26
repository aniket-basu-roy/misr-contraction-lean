module
public import StaggerClock
public import StaggerAdj
public import StaggerRealize
public import StaggerBoundary

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B) [Std.IsLinearOrder X]
open Marked Opened Lean.Grind
variable [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]

def Ground (L : Nat → Layer X P X N mate) (k : Fin m) (e : Copy P X × Copy P X) :=
  (L k.val).Primitive e.1 e.2 ∧ (L k.val).pathOnly e.1.1 ∧ (L k.val).pathOnly e.2.1

def ReturnAt (B : Plan J X m L) (a : Label J m N) (e : Copy P X × Copy P X) :=
  ∃ t r, Both (B:=B) a t ∧ (B.pending a.1).pair.tip r t = e.1 ∧
    (B.pending a.1).pair.tip (!r) t = e.2

omit [Std.IsLinearOrder X] [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X] in
theorem ReturnAt.owner {a : Label J m N} {e : Copy P X × Copy P X}
    (h : ReturnAt B a e) : B.Reserved a e.1 := by
  obtain ⟨t,r,b,x,_⟩ := h
  exact ⟨r,t,b r,x⟩

omit [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X] in
theorem return_flag {a : Label J m N} {e : Copy P X × Copy P X}
    (h : ReturnAt B a e) : R.flag e = true := by
  obtain ⟨t,r,b,x,y⟩ := h
  exact (R.flag_iff e.1 e.2).mpr ⟨a,t,r,.inl b,x,y⟩

variable (U : Displays B)

/-- One unrestricted return permits a transfer that breaks a cycle. For
two or more occurrences require one whole opened factor, at one residue. -/
def table : Permissions J X P m N := fun k a w =>
  Switches flip w ∧ (∀ e ∈ w, Ground L k e ∨ ReturnAt B a e) ∧
    (hits R.flag w ≤ 1 ∨ R.phase (U a) k.val w)

theorem table_reverse {k : Fin m} {a : Label J m N} {w : Word (Copy P X)}
    (h : R.table U k a w) : R.table U k a (back w) := by
  refine ⟨switches_back flip_flip h.1,?_,?_⟩
  · intro f hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
    rcases h.2.1 e (List.mem_reverse.mp he) with ⟨p,l,r⟩|⟨t,b,p,x,y⟩
    · exact .inl ⟨p.reverse,r,l⟩
    · exact .inr ⟨t,!b,p,y,by simpa using x⟩
  · rw [R.flag_back]
    exact h.2.2.imp_right (R.phase_reverse U)

theorem table_factor (k : Fin m) (a : Label J m N) (x y z : Word (Copy P X))
    (h : R.table U k a (x ++ (y ++ z))) : R.table U k a y := by
  refine ⟨switches_take y z (switches_drop x _ h.1),fun e he =>
    h.2.1 _ (List.mem_append_right x (List.mem_append_left z he)),?_⟩
  rcases h.2.2 with b|p
  · left
    simp only [← Phase.filter_hits,List.filter_append,List.length_append] at b ⊢
    omega
  · exact .inr (R.phase_factor U k x y z p)

theorem table_flagged {k : Fin m} {a : Label J m N} {w : Word (Copy P X)}
    (h : R.table U k a w) {e : Copy P X × Copy P X} (he : e ∈ w)
    (hit : R.flag e = true) : ReturnAt B a e := by
  rcases h.2.1 _ he with base|ret
  · have zero := R.flag_old _ _ base.1.used
    exact False.elim (Bool.false_ne_true (zero.symm.trans hit))
  · exact ret

/-- On the owning list the short-word branch is exactly the primitive
adjacency/return rule. This is a characterization in both directions. -/
theorem table_iff (k : Fin m) (a : Label J m N) (hk : (B.pending a.1).InternalAt a.2 k)
    (w : Word (Copy P X)) (touch : ∀ e ∈ w, (R.primitive k a).touches e.1) :
    R.table U k a w ↔ Switches flip w ∧
      (∀ e ∈ w, (∃ t, (R.primitive k a).dom t ∧ (R.primitive k a).Adj t e.1 e.2) ∨
        ReturnAt B a e) ∧ (hits R.flag w ≤ 1 ∨ R.phase (U a) k.val w) := by
  constructor
  · exact fun h => ⟨h.1,fun e he =>
      (h.2.1 _ he).imp_left (R.local_edge k a hk (touch _ he)).mpr,h.2.2⟩
  · exact fun h => ⟨h.1,fun e he =>
      (h.2.1 _ he).imp_left (R.local_edge k a hk (touch _ he)).mp,h.2.2⟩

theorem phase_realized {k : Fin m} {a : Label J m N} {w : Word (Copy P X)}
    (hw : R.phase (U a) k.val w) :
    (B.pending a.1).InternalAt a.2 k ∧ R.omitIndex a ≠ k ∧ R.table U k a w ∧
      ∀ e ∈ w, (R.primitive k a).touches e.1 ∧ (R.primitive k a).touches e.2 := by
  have raw := hw
  cases u : U a with
  | plain _ => rw [u] at hw; exact False.elim hw
  | moving A c ts res eq =>
    rw [u,phase] at hw
    obtain ⟨Q,p,s⟩ := hw
    obtain ⟨hk,ne⟩ := R.permit_max a A c ts res eq (k:=k) Q p
    have read := R.realize a A c ts res eq (k:=k) Q p
    have sub : ∀ e ∈ w, e ∈ Q.path := by
      obtain ⟨x,y,ee⟩ := s
      rw [ee]
      exact fun _ he => List.mem_append_right x (List.mem_append_left y he)
    refine ⟨hk,ne,⟨Q.contains_switches s,?_,.inr raw⟩,fun e he =>
      ⟨(read.2 e (sub e he)).1,(read.2 e (sub e he)).2.1⟩⟩
    intro e he
    cases f : R.flag e with
    | false => exact .inl ((read.2 e (sub e he)).2.2 f)
    | true => exact .inr (R.permit_hit a A c ts res eq Q s he f)

end MISR.Walk.Overlay.Plan.Round

