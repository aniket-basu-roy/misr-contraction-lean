module
public import EndBatch

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
variable {X P : Type} [LE X] {m N : Nat}
    {mate : Copy P X → Option (Copy P X)} {L : Nat → Layer X P X N mate}

namespace Component
variable {next : Copy P X → Option (Copy P X)} {M : Nat}

/-- Every original strip is present with its precise word table. Every
nonempty destination strip comes from the list. Only blank strips may
be inserted to obtain the common address size. -/
structure Represents (p : List (Component next)) (G : Layer X P X M next) : Prop where
  count : liveCount (fun i => (G.rows i).dom) ≤ (p.map size).sum
  covers : ∀ v, G.covered v ↔ ∃ A ∈ p, A.layer.covered v
  includes : ∀ A ∈ p, ∀ s, ∃ j, G.rows j = A.layer.rows s ∧
    G.cyclicWords j = A.layer.cyclicWords s
  reads : ∀ i, (∃ x, (G.rows i).dom x) →
    ∃ A ∈ p, ∃ s, G.rows i = A.layer.rows s ∧ G.cyclicWords i = A.layer.cyclicWords s

theorem combine (p : Fin m → List (Component next))
    (h : ∀ k, (p k).Pairwise apart) :
    ∃ M, ∃ out : Nat → Layer X P X M next,
      ∀ k : Fin m, Represents (p k) (out k.val) := by
  cases m with
  | zero => exact ⟨0,fun _ => join [] .nil,fun k => Fin.elim0 k⟩
  | succ m =>
    obtain ⟨M,out,good⟩ := pad_layers (fun k => (flat (p k)).length)
      (fun k => join (p k) (h k)) ⟨0,Nat.zero_lt_succ _⟩
    refine ⟨M,out,fun k => ?_⟩
    obtain ⟨limit,cov,_,inc,read⟩ := good k
    refine ⟨by rw [← flat_size]; exact limit,fun v =>
      (cov v).trans (covered (p k) (h k) v),?_,?_⟩
    · intro A a s
      obtain ⟨i,e,g⟩ := included (p k) (h k) A a s
      obtain ⟨j,b,c⟩ := inc i
      exact ⟨j,b.trans e,c.trans g⟩
    · intro i live
      obtain ⟨j,b,c⟩ := read i live
      obtain ⟨A,a,s,e,g⟩ := origin (p k) (h k) j
      exact ⟨A,a,s,b.trans e,c.trans g⟩

end Component

namespace Catalog
variable [LT X] {next : Copy P X → Option (Copy P X)} {M : Nat}
    (C : Catalog m L) (T : Transfer P X) (E : C.EventsAt)

theorem stored_components (k : Fin m) (p : List (Component next))
    (G : Layer X P X M next) (rep : Component.Represents p G)
    (ok : ∀ A ∈ p, C.StoredAt T E k A.layer) :
    C.StoredAt T E k G := by
  constructor
  · intro i path x hx
    obtain ⟨A,a,s,e,_⟩ := rep.reads i ⟨x,hx⟩
    rw [e] at path hx ⊢
    exact (ok A a).paths s path x hx
  · rintro ⟨i,cyc,live⟩
    obtain ⟨A,a,s,e,g⟩ := rep.reads i live
    rw [e] at cyc live
    obtain ⟨r,b,hi,table⟩ := (ok A a).cycles ⟨s,cyc,live⟩
    exact ⟨r,b,hi,g.trans table⟩

theorem assemble (p : Fin m → List (Component next))
    (out : Nat → Layer X P X M next)
    (rep : ∀ k : Fin m, Component.Represents (p k) (out k.val))
    (ok : ∀ k, ∀ A ∈ p k, C.StoredAt T E k A.layer) :
    C.Packed T E out := by
  have stored := fun k => C.stored_components T E k (p k) (out k.val) (rep k) (ok k)
  exact ⟨fun k => (stored k).paths,fun k => (stored k).cycles⟩

/-- Finite component lists may have different lengths and different
component sizes in every version. The output has common finite size. -/
theorem pack_components (p : Fin m → List (Component next))
    (h : ∀ k, (p k).Pairwise Component.apart)
    (ok : ∀ k, ∀ A ∈ p k, C.StoredAt T E k A.layer) :
    ∃ M, ∃ out : Nat → Layer X P X M next,
      (∀ k : Fin m, Component.Represents (p k) (out k.val)) ∧
      C.Packed T E out ∧ LocalLift m T.send (oldOffers L) (oldOffers out) := by
  obtain ⟨M,out,rep⟩ := Component.combine p h
  have storage := C.assemble T E p out rep ok
  exact ⟨M,out,rep,storage,C.packed_lift T E out storage⟩

theorem stored_fillers (k : Fin m) (G : Layer X P X M next)
    (single : ∀ i, (∃ x, (G.rows i).dom x) →
      (G.rows i).cyclic = false ∧ (G.rows i).d = 0) :
    C.StoredAt T E k G := by
  constructor
  · intro i _ x hx
    exact .inl (by rw [(single i ⟨_,hx⟩).2]; rfl)
  · rintro ⟨i,cyc,live⟩
    rw [(single i live).1] at cyc
    contradiction

end Catalog

end MISR.Walk.Overlay.Cyclic

