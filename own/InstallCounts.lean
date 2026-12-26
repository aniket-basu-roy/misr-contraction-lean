module
public import InstallOwnership
public import InstallCarry
public import InstallInteriorGraph

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B)

/-- Sum over the m versions. The common finite padding is excluded. -/
noncomputable def total (m : Nat) (L : Nat → Layer X P X N mate) :=
  ((List.finRange m).map fun k => size (L k.val)).sum

theorem sum_growth {I : Type} (s t : I → Nat) (c : Nat) (h : ∀ i, t i ≤ s i + c)
    (l : List I) : (l.map t).sum ≤ (l.map s).sum + l.length*c := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have e := h i
    omega

variable [Std.IsLinearOrder X] (W : Permissions J X P m N)
    {M : Nat} (out : Nat → Layer X P X M R.next)

/-- Padding may only add empty strips. The two inclusion statements
concern whole lists, including the raw permission table on each. -/
def Packed : Prop :=
  ∀ k : Fin m,
    size (out k.val) ≤ (R.addresses k).length ∧
    (∀ v, (out k.val).covered v ↔ (R.rebuilt k W).covered v) ∧
    (∀ v, (out k.val).pathOnly v ↔ (R.rebuilt k W).pathOnly v) ∧
    (∀ i, ∃ j, (out k.val).rows j = (R.rebuilt k W).rows i ∧
      (out k.val).cyclicWords j = (R.rebuilt k W).cyclicWords i) ∧
    (∀ i, (∃ x, ((out k.val).rows i).dom x) → ∃ j,
      (out k.val).rows i = (R.rebuilt k W).rows j ∧
      (out k.val).cyclicWords i = (R.rebuilt k W).cyclicWords j)

theorem pack : ∃ M, ∃ out : Nat → Layer X P X M R.next, R.Packed W out :=
  pad_layers (fun k => (R.addresses k).length) (fun k => R.rebuilt k W) ⟨0,R.D.pos⟩

variable (h : R.Packed W out)
include h

theorem by_version (k : Fin m) :
    size (out k.val) ≤ size (L k.val) + 3*(R.active.length + R.D.keys.length) :=
  Nat.le_trans (h k).1 (R.addr_bound k)

theorem count :
    total m out ≤ total m L + 3*m*(R.active.length + R.D.keys.length) := by
  have e := sum_growth (fun k : Fin m => size (L k.val)) (fun k => size (out k.val))
    _ (R.by_version W out h) (List.finRange m)
  rw [List.length_finRange,← Nat.mul_assoc m 3,Nat.mul_comm m 3] at e
  exact e

theorem cover (k : Fin m) (v : P × X) : (out k.val).covered v ↔ (L k.val).covered v :=
  ((h k).2.1 v).trans (R.covered k W v)

/-- A covered old physical vertex has exactly one owner in the next
layer. Conversely every new owner has a unique old preimage. -/
theorem ownership (k : Fin m) (v : P × X) :
    ((L k.val).covered v ↔ ∃ i d t, (out k.val).rowAt i d t v ∧
      ∀ j e u, (out k.val).rowAt j e u v → i = j ∧ d = e ∧ t = u) ∧
    ((out k.val).covered v ↔ ∃ i d t, (L k.val).rowAt i d t v ∧
      ∀ j e u, (L k.val).rowAt j e u v → i = j ∧ d = e ∧ t = u) := by
  constructor
  · rw [← R.cover W out h k v]
    constructor
    · rintro ⟨i,d,t,g⟩
      exact ⟨_,_,_,g,fun _ _ _ => (out k.val).row_unique g⟩
    · rintro ⟨_,_,_,g,_⟩; exact ⟨_,_,_,g⟩
  · rw [R.cover W out h k v]
    constructor
    · rintro ⟨i,d,t,g⟩
      exact ⟨_,_,_,g,fun _ _ _ => (L k.val).row_unique g⟩
    · rintro ⟨_,_,_,g,_⟩; exact ⟨_,_,_,g⟩

theorem final_safe (p : B.Point) (r : Bool) (k : Fin m) :
    (out k.val).pathOnly (p.tip r).1 :=
  ((h k).2.2.1 _).mpr (R.safe k W p r)

theorem cycle_unchanged (k : Fin m) (a : Fin N)
    (cyc : ((L k.val).rows a).cyclic = true) (live : ∃ t, ((L k.val).rows a).dom t) :
    ∃ i, (out k.val).rows i = (L k.val).rows a ∧
      (out k.val).cyclicWords i = (L k.val).cyclicWords a := by
  obtain ⟨i,d,f⟩ := R.intact k W (R.noCyclic k cyc) live
  obtain ⟨j,g,p⟩ := (h k).2.2.2.1 i
  exact ⟨j,g.trans d,p.trans f⟩

theorem primitive_kept (k : Fin m) (a : Label J m N)
    (hk : (B.pending a.1).InternalAt a.2 k)
    (live : ∃ x, (B.batch a).reserve false x) :
    ∃ i, (out k.val).rows i = R.primitive k a ∧ (out k.val).cyclicWords i = W k a := by
  obtain ⟨i,d,f⟩ := R.primitive_output k W hk live
  obtain ⟨j,g,p⟩ := (h k).2.2.2.1 i
  exact ⟨j,g.trans d,p.trans f⟩

end MISR.Walk.Overlay.Plan.Round

