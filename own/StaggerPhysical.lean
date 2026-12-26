module
public import StaggerMulti
public import StaggerExact

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B) [Std.IsLinearOrder X]
open Marked Opened Lean.Grind
variable [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]
variable (U : Displays B) {M : Nat} (out : Nat → Layer X P X M R.next)
    (h : R.Packed (R.table U) out)
include h

variable (a : Label J m N) {j : Fin m} (A : Charts (B.pending a.1) a.2 j)
    (c : Complete X) (ts : List {t // (B.pending a.1).cell a.2 t}) (res : Fin m)
    (eq : B.batch a = A.batch c ts res)
    (u : U a = .moving A c ts res eq)

include eq in
/-- A single directed traversal across even a forbidden phase boundary
remains a walk allowance. This includes fixed and unlisted parameters. -/
theorem one_allowed (k : Fin m) (hk : (B.pending a.1).InternalAt a.2 k)
    (ne : R.omitIndex a ≠ k) {e : Copy P X × Copy P X} (ret : ReturnAt B a e) :
    oldOffers out k.val [e] := by
  have word : R.table U k a [e] := by
    refine ⟨True.intro,?_,.inl ?_⟩
    · intro f hf
      obtain rfl := List.mem_singleton.mp hf
      exact .inr ret
    · simp [hits,R.return_flag ret]
  refine .inr (.inr ((R.loop_normal U out h k (by simp : [e] ≠ [])).mpr
    (.inr ⟨a,hk,ne,word,?_⟩)))
  intro f hf
  obtain rfl := List.mem_singleton.mp hf
  obtain ⟨t,r,b,x,y⟩ := ret
  let T := R.primitive k a
  let p := (a.2 k false).2
  have live := (R.primitive_dom k hk t).mpr (b false)
  have base : T.tip p t = (B.pending a.1).pair.tip false t := R.tip k (.inl a) false live
  have ready : A.ready c ts res t := by rw [Both,eq] at b; exact b
  have live' : T.dom (A.swapAddress true t) := by
    apply (R.primitive_dom k hk _).mpr
    rw [eq]
    exact (A.ready_into c ts res ready).1
  have tail : T.tip (!p) (A.swapAddress true t) = (B.pending a.1).pair.tip true t :=
    A.return_tip c ts res hk ready
  have both : ∀ s, T.touches ((B.pending a.1).pair.tip s t) := by
    intro s
    cases s
    · rw [← base]; exact ⟨_,_,T.last_le p,live,rfl⟩
    · rw [← tail]; exact ⟨_,_,T.last_le (!p),live',rfl⟩
  rw [← x,← y]
  exact ⟨both _,both _⟩

variable (Q : Run (R.system a A c ts res eq))

include u

theorem full_word (many : 2 ≤ Q.n) (k : Fin m) :
    oldOffers out k.val Q.path ↔ Q.permits k.val := by
  have mem : Q.jump 0 ∈ Q.path := by
    unfold Run.path
    cases l : Q.n with
    | zero => omega
    | succ d => simp [chain]
  have hit := Q.flagged 0 (by omega)
  have count : 2 ≤ hits R.flag Q.path := by rw [Q.count_path]; exact many
  obtain ⟨t,r,b,x,_,_⟩ := R.jump_address a A c ts res eq Q 0 (by omega)
  have own : B.Reserved a (Q.jump 0).1 := ⟨r,t,b r,x⟩
  rw [R.common_atom U out h count mem hit own k,u,phase]
  exact Q.offers_full many k.val

/-- The promised endpoint case, evaluated on the *installed layers*.
The two individual jumps can both remain available when the word is cut. -/
theorem installed_boundary (two : Q.n = 2) {d : Nat}
    (atZ : Q.point 1 = ((R.system a A c ts res eq).grid Q.b).z d)
    (l : Nat) (hl : l < (winners B a).size) :
    let V := winners B a
    (oldOffers out (V.atIdx l) Q.path ↔ l ≠ R.skip a ∧
       d % V.size ≠ l ∧ (d+1) % V.size ≠ l) ∧
    (l ≠ R.skip a → ∀ i, i < 2 → oldOffers out (V.atIdx l) [Q.jump i]) := by
  intro V
  let k : Fin m := ⟨V.atIdx l,V.valid l hl⟩
  constructor
  · exact (R.full_word U out h a A c ts res eq u Q (by omega) k).trans
      (Q.pair_permits two atZ l hl)
  · intro non i hi
    have hk := (winners_spec B a k).mp ⟨l,hl,rfl⟩
    have ne : R.omitIndex a ≠ k := by
      intro drop
      have skip := R.block_skip a A c ts res eq Q.b
      exact non (V.distinct l _ hl skip.1 (skip.2.trans (congrArg Fin.val drop)).symm)
    obtain ⟨t,r,b,x,y,_⟩ := R.jump_address a A c ts res eq Q i (by omega)
    exact R.one_allowed U out h a A c ts res eq k hk ne ⟨t,r,b,x,y⟩

end MISR.Walk.Overlay.Plan.Round

