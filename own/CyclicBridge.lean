module
public import CyclicPacked

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B) [Std.IsLinearOrder X]
open Cyclic Marked Opened Lean.Grind
variable [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]

variable (U : Displays B) {M : Nat} (out : Nat → Layer X P X M R.next)
    (h : R.Packed (R.table U) out)
include h

/-- Build a catalog before choosing any transfer or its events. -/
theorem after_rebuild (old : Catalog m L) : Nonempty (Catalog m out) := by
  have existsBook (k : Fin m) (r : Live (out k.val)) :
      ∃ D : Book m k.val ((out k.val).rows r.val), D.Native (out k.val) r.val := by
    apply R.native_rebuild k U out h _ r.val r.property.1 r.property.2
    intro s cyc live
    exact ⟨old.book k ⟨s,cyc,live⟩,old.stored k ⟨s,cyc,live⟩⟩
  exact ⟨⟨fun k r => (existsBook k r).choose,fun k r => (existsBook k r).choose_spec⟩⟩

theorem origin_fixed {w : Word (Copy P X)} (k : Fin m) (off : oldOffers out k.val w)
    (many : 2 ≤ hits R.flag w) :
    ∃ a base l, FixedBlockData m (oldOffers L) (oldOffers out) R.flag w base (winners B a) l := by
  obtain ⟨a,_,all⟩ := R.common_phase U out h k off many
  have p := (all k).mp off
  cases e : U a with
  | plain _ => rw [e] at p; exact False.elim p
  | moving A c ts res eq =>
    rw [e,phase] at p
    let S := R.system a A c ts res eq
    obtain ⟨Q,_,sub⟩ := p
    obtain ⟨j,_,pos,gap,shared,between,exactP,cut⟩ := Q.fixed S.covers_self sub many
    have inc : ∀ i, i < m → oldOffers out i w → S.offers i w := by
      intro i hi hw
      have q := (all ⟨i,hi⟩).mp hw
      rw [e] at q
      exact q
    exact ⟨a,Q.part (j+1),min (Q.cell j) (Q.cell (j + hits R.flag w)) + 1,pos,gap,shared,
      fun i hi o => between i hi (inc i hi o),exactP,
      fun b hb o => cut b hb (inc _ ((winners B a).valid b hb) o)⟩

variable (C : Catalog m out) (T : Transfer P X) (E : C.EventsAt)

/-- No modulus, old factor, or starting label is chosen anew after
a transfer. The statement also covers marked paths with several hits. -/
theorem origin_after_transfer {w : Word (Copy P X)}
    (many : 2 ≤ hits (T.painted R.flag) w)
    (off : ∃ i, i < m ∧ C.result T E i w) :
    ∃ u a base l, Carries T.send u w ∧
      (∀ v, Carries T.send v w → v = u) ∧
      (∀ i, i < m → C.result T E i w → oldOffers out i u) ∧
      FixedBlockData m (oldOffers L) (oldOffers out) R.flag u base (winners B a) l ∧
      FixedBlockData m (oldOffers L) (C.result T E) (T.painted R.flag) w base (winners B a) l := by
  have pos : 0 < w.length := by cases w <;> simp [hits] at *
  obtain ⟨u,carried,_,unique,all⟩ := C.simultaneous T E pos off
  obtain ⟨j,hj,hw⟩ := off
  rw [← carried.hits_eq (T.paint R.flag)] at many
  obtain ⟨a,base,l,fixed⟩ := R.origin_fixed U out h ⟨j,hj⟩ (all j hj hw) many
  exact ⟨u,a,base,l,carried,unique,all,fixed,
    fixed.transport T.inj (C.localLift T E) carried (T.paint R.flag) pos⟩

/-- Even when the address is exactly a phase boundary, losing outer
copies cannot create a witness by concatenating two single jumps. -/
theorem endpoint_after_transfer (a : Label J m N) {j : Fin m}
    (A : Charts (B.pending a.1) a.2 j) (c : Complete X)
    (ts : List {t // (B.pending a.1).cell a.2 t}) (res : Fin m)
    (eq : B.batch a = A.batch c ts res) (u : U a = .moving A c ts res eq)
    (Q : Run (R.system a A c ts res eq)) (two : Q.n = 2) {d : Nat}
    (atZ : Q.point 1 = ((R.system a A c ts res eq).grid Q.b).z d)
    (l : Nat) (hl : l < (winners B a).size)
    {w : Word (Copy P X)} (hc : Carries T.send Q.path w)
    (off : C.result T E ((winners B a).atIdx l) w) :
    l ≠ R.skip a ∧ d % (winners B a).size ≠ l ∧ (d+1) % (winners B a).size ≠ l := by
  have pos : 0 < w.length := by
    rw [← hc.length_eq]
    have hitsTwo := Q.count_path.trans two
    cases e : Q.path
    · rw [e,hits] at hitsTwo; contradiction
    · simp
  have old := hc.all_witnesses T.inj (C.localLift T E) pos _ ((winners B a).valid l hl) off
  exact (R.installed_boundary U out h a A c ts res eq u Q two atZ l hl).1.mp old

end MISR.Walk.Overlay.Plan.Round

