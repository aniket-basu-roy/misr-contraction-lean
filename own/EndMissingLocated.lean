module
public import EndMissingStrip
public import EndBatchApart
public import EndFiberPiece

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic.EndMissing
open EndFiber
variable {P X : Type} [LE X] {T : Transfer P X} {S : Strip X P X} {V : X → Prop}
    {next : Copy P X → Option (Copy P X)} {p : Bool}

variable {N m : Nat} {mate : Copy P X → Option (Copy P X)}

/-- Exactly the vertices reachable by traveling inward from a surviving
tip. Internal fragments away from either end are handled separately. -/
def EndVertex (T : Transfer P X) (S : Strip X P X) (V : X → Prop) (v : P × X) :=
  ∃ r x i z, V x ∧ i ≤ S.d ∧ reaches T S r x i ∧
    T.send (S.orientedEntry r x i) = some z ∧ z.1 = v

theorem blocked (miss : Absent T S V p) {x : X} (hx : V x) (i : Nat) :
    ¬ reaches T S p x i := by
  intro h
  have e := miss x hx
  rw [← S.orientedEntry_start] at e
  cases i with
  | zero =>
    have q := h.1
    rw [e] at q
    contradiction
  | succ i =>
    obtain ⟨_,bad,_⟩ := h.2 0 (Nat.zero_lt_succ _)
    exact nomatch e.symm.trans bad

theorem EndVertex.source {v : P × X} (h : EndVertex T S V v)
    (inside : ∀ x, V x → S.dom x) : T.fromPiece S V v := by
  obtain ⟨r,x,i,_,hx,hi,_,sent,hv⟩ := h
  exact ⟨_,_,⟨x,_,hx,origin_le S r hi,inside x hx,(origin_vertex S r i x).symm⟩,sent,hv⟩

namespace Data
variable (G : Layer X P X N mate) (s : Fin N) (A : Data T (G.rows s) V next)
    (yes : Present T (G.rows s) V p) (no : Absent T (G.rows s) V (!p))

include no in
theorem covered_iff (v : P × X) :
    (A.layer G s yes).covered v ↔ EndVertex T (G.rows s) V v := by
  constructor
  · rintro ⟨_,j,x,hj,hx,eq⟩
    have le := Nat.le_trans hj (depth_le yes)
    exact ⟨p,x,j,_,hx,le,(A.reach yes hx le).mpr hj,A.arrive yes hx hj,eq⟩
  · rintro ⟨r,x,i,z,hx,hi,reach,sent,hz⟩
    have rp : r = p := by
      by_cases eq : r = p
      · exact eq
      have e : r = !p := by cases r <;> cases p <;> simp_all
      rw [e] at reach
      exact False.elim (blocked no hx i reach)
    subst r
    have bound := (A.reach yes hx hi).mp reach
    exact ⟨0,i,x,bound,hx,(congrArg Prod.fst
      (Option.some.inj ((A.arrive yes hx bound).symm.trans sent))).trans hz⟩

variable [LT X] {L : Nat → Layer X P X N mate} (C : Catalog m L)
    (T : Transfer P X) (E : C.EventsAt) (k : Fin m) (r : Live (L k.val)) (a : X)
    (next : Copy P X → Option (Copy P X))

abbrev region := (C.book k r).piece (E k r) T a

variable (F : Data T ((L k.val).rows r.val) (region C T E k r a) next)
    (present : Present T ((L k.val).rows r.val) (region C T E k r a) p)
    (absent : Absent T ((L k.val).rows r.val) (region C T E k r a) (!p))

include absent in
theorem stored : C.StoredAt T E k (F.layer (L k.val) r.val present) := by
  constructor
  · intro _ _ t ht
    refine .inr (.inr ⟨r,.inr ⟨a,broken absent,?_⟩⟩)
    intro f hf
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hf
    have le := List.mem_range.mp hi
    obtain ⟨e,prim,sent⟩ := F.edge present ht
      (z:=flip ((F.strip present).entry t i)) (w:=(F.strip present).entry t (i+1))
      ⟨i,le,.inl ⟨rfl,rfl⟩⟩
    exact ⟨e,.inl prim,sent⟩
  · rintro ⟨_,cyc,_⟩
    contradiction

noncomputable def one (absent : Absent T ((L k.val).rows r.val) (region C T E k r a) (!p)) :
    C.Located T E k next where
  r := r
  a := a
  item := Component.singleton (F.layer (L k.val) r.val present)
  source v h := ((F.covered_iff _ _ present absent v).mp h).source F.inside
  stored := F.stored C T E k r a next present absent

def zero : C.Located T E k next where
  r := r
  a := a
  item := Component.singleton (Component.join [] .nil)
  source := by rintro v ⟨i,_⟩; exact Fin.elim0 i
  stored := C.stored_fillers T E k _ (fun i => Fin.elim0 i)

end Data

end MISR.Walk.Overlay.Cyclic.EndMissing

