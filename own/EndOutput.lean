module
public import EndRequest

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}
open EndFiber EndMissing
variable [LE X] [LT X] {N m : Nat} {mate next : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {T : Transfer P X} {C : Catalog m L}
    {E : C.EventsAt} {k : Fin m}

namespace Catalog
namespace Request
variable (J : C.Request T E k)
variable [Std.IsLinearOrder X] (maps : C.HasMaps) (matched : C.Matched)
    (carry : CarriedMate T mate next)

noncomputable def component : Component next := (J.realize maps matched carry).choose

theorem correct : EndSpec T J.book J.region (J.component maps matched carry) :=
  (J.realize maps matched carry).choose_spec

noncomputable def located := J.locate (J.correct maps matched carry)

theorem key_eq : (J.located maps matched carry).key = J.key := rfl

end Request

/-- The output specification tests the actual layer, including all
source pieces, without any choice of orientations on target words. -/
structure EndOutput (p : List (C.Request T E k)) {M : Nat} (A : Layer X P X M next) : Prop where
  count : liveCount (fun i => (A.rows i).dom) ≤ 5 * p.length
  covers : ∀ v, A.covered v ↔ ∃ J ∈ p, J.vertex v
  edges : ∀ z w, A.Primitive z w ↔ ∃ J ∈ p, J.edge z w
  path : ∀ i, (∃ x, (A.rows i).dom x) → (A.rows i).cyclic = false
  origin : ∀ i, (∃ x, (A.rows i).dom x) →
    ∃ J ∈ p, ∀ x, (A.rows i).dom x → ∀ z w, (A.rows i).Adj x z w → J.edge z w

variable {p : List (C.Request T E k)} {M : Nat} {A : Layer X P X M next}

theorem EndOutput.owner (H : EndOutput p A) {J : C.Request T E k} (mem : J ∈ p)
    {v : P × X} (h : J.vertex v) :
    ∃ j d t, A.rowAt j d t v ∧ ∀ l f x, A.rowAt l f x v → l = j ∧ f = d ∧ x = t := by
  obtain ⟨j,d,t,g⟩ := (H.covers v).mpr ⟨J,mem,h⟩
  exact ⟨j,d,t,g,fun _ _ _ a => A.row_unique a g⟩

variable [Std.IsLinearOrder X] (maps : C.HasMaps) (matched : C.Matched)
    (carry : CarriedMate T mate next)

theorem endOutput_of_rep
    (rep : Component.Represents (p.map (fun J => J.component maps matched carry)) A) :
    EndOutput p A := by
  have reads (i : Fin M) (live : ∃ x, (A.rows i).dom x) :
      ∃ J ∈ p, ∃ j, A.rows i = (J.component maps matched carry).layer.rows j := by
    obtain ⟨B,m,j,eq,_⟩ := rep.reads i live
    obtain ⟨J,h,rfl⟩ := List.mem_map.mp m
    exact ⟨J,h,j,eq⟩
  refine ⟨Nat.le_trans rep.count ?_,?_,?_,?_,?_⟩
  · clear reads rep
    induction p with
    | nil => simp
    | cons J p ih =>
      have h := (J.correct maps matched carry).bound
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  · intro v
    rw [rep.covers]
    constructor
    · rintro ⟨B,m,h⟩
      obtain ⟨J,hj,rfl⟩ := List.mem_map.mp m
      exact ⟨J,hj,((J.correct maps matched carry).covers v).mp h⟩
    · rintro ⟨J,hj,h⟩
      exact ⟨_,List.mem_map_of_mem hj,((J.correct maps matched carry).covers v).mpr h⟩
  · intro z w
    constructor
    · rintro ⟨i,t,h,a⟩
      obtain ⟨J,hj,j,e⟩ := reads i ⟨t,h⟩
      rw [e] at h a
      exact ⟨J,hj,((J.correct maps matched carry).edges z w).mp ⟨j,t,h,a⟩⟩
    · rintro ⟨J,hj,h⟩
      obtain ⟨j,t,h,a⟩ := ((J.correct maps matched carry).edges z w).mpr h
      obtain ⟨i,e,_⟩ := rep.includes (J.component maps matched carry) (List.mem_map_of_mem hj) j
      exact ⟨i,t,by rw [e]; exact h,by rw [e]; exact a⟩
  · intro i live
    obtain ⟨J,_,j,e⟩ := reads i live
    rw [e]
    exact (J.correct maps matched carry).paths j
  · intro i live
    obtain ⟨J,m,j,e⟩ := reads i live
    refine ⟨J,m,?_⟩
    rw [e]
    exact fun x d z w h => ((J.correct maps matched carry).edges z w).mp ⟨j,x,d,h⟩

end Catalog

end MISR.Walk.Overlay.Cyclic

