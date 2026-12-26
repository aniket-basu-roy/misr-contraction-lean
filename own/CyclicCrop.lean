module
public import CyclicBridge

@[expose] public section
namespace MISR.Walk.Opened.Run
variable {X C K : Type} [LT X] {m : Nat} {A : Offers C} {M : Matching C}
    {F : Classifier C} {S : System X C K m A M F} (Q : Run S)

/-- Both outer fragments can be lost. If all the jumps are still
present, they impose exactly the full interval of phase tests. -/
theorem crop_iff {u : Word C} (sub : Q.contains u) (all : hits F u = Q.n)
    (many : 2 ≤ hits F u) (i : Nat) :
    S.offers i u ↔ Q.permits i := by
  refine ⟨?_,fun p => ⟨Q,p,sub⟩⟩
  intro off
  obtain ⟨d,lim,_,_,_,_,_,cut⟩ := Q.fixed S.covers_self sub many
  rw [all] at lim cut
  have zero : d = 0 := by omega
  subst d
  have first : min (Q.cell 0) (Q.cell (0+Q.n)) + 1 = Q.lo+1 := by
    have := Q.order
    unfold cell n
    cases Q.rev <;> simp <;> omega
  rw [first] at cut
  have off' := off
  obtain ⟨T,p,st⟩ := off
  rw [permits,← Q.same_block T sub st many] at p
  obtain ⟨k,hk,rfl,ne,_⟩ := p
  exact ⟨k,hk,rfl,ne,(zone_iff Q.order).mpr fun b l r =>
    cut _ hk off' b l (by unfold n; omega)⟩

end MISR.Walk.Opened.Run

namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B) [Std.IsLinearOrder X]
open Cyclic Marked Opened Lean.Grind
variable [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]

variable (U : Displays B) {M : Nat} (out : Nat → Layer X P X M R.next)
    (h : R.Packed (R.table U) out)
include h


variable (a : Label J m N) {j : Fin m}
    (A : Charts (B.pending a.1) a.2 j) (c : Complete X)
    (ts : List {t // (B.pending a.1).cell a.2 t}) (res : Fin m)
    (eq : B.batch a = A.batch c ts res) (u : U a = .moving A c ts res eq)
    (Q : Run (R.system a A c ts res eq))
include u

theorem crop_witnesses {v : Word (Copy P X)} (sub : Q.contains v)
    (all : hits R.flag v = Q.n) (many : 2 ≤ hits R.flag v) (k : Fin m) :
    oldOffers out k.val v ↔ Q.permits k.val := by
  obtain ⟨x,e,y,word,_,hit,_⟩ := first_hit (show 0 < hits R.flag v by omega)
  have mem : e ∈ v := by rw [word]; simp
  obtain ⟨t,r,b,z,_⟩ := R.permit_hit a A c ts res eq Q sub mem hit
  have own : B.Reserved a e.1 := ⟨r,t,b r,z⟩
  rw [R.common_atom U out h many mem hit own k,u,phase]
  exact Q.crop_iff sub all many k.val

theorem cropped_endpoint (T : Transfer P X) {target : Offers (Copy P X)}
    (lift : LocalLift m T.send (oldOffers out) target)
    {v w : Word (Copy P X)} (two : Q.n = 2) {d : Nat}
    (atZ : Q.point 1 = ((R.system a A c ts res eq).grid Q.b).z d)
    (sub : Q.contains v) (both : hits R.flag v = 2) (hc : Carries T.send v w)
    (l : Nat) (hl : l < (winners B a).size) (off : target ((winners B a).atIdx l) w) :
    l ≠ R.skip a ∧ d % (winners B a).size ≠ l ∧ (d+1) % (winners B a).size ≠ l := by
  have pos : 0 < w.length := by
    rw [← hc.length_eq]
    cases v <;> simp [hits] at *
  let k : Fin m := ⟨_,(winners B a).valid l hl⟩
  have old := hc.all_witnesses T.inj lift pos _ k.isLt off
  have p := (R.crop_witnesses U out h a A c ts res eq u Q sub (both.trans two.symm)
    (by omega) k).mp old
  exact (Q.pair_permits two atZ l hl).mp p

end MISR.Walk.Overlay.Plan.Round

