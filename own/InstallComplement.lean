module
public import InstallExclusive
public import InstallGap

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B)

variable [Std.IsLinearOrder X] (k : Fin m)

def Removed (i : Fin N) (x : X) :=
  ∃ w r t, Uses k w r ∧ R.region k w t ∧ idx k w r = i ∧ coord k w r t = x

noncomputable def size (G : Layer X P X N mate) : Nat := by
  exact liveCount (fun i => (G.rows i).dom)

theorem complement :
    ∃ g : List (GapSlice X N), g.Nodup ∧ g.length ≤ size (L k.val) + 2*(R.jobs k).length ∧
      (∀ i x, (∃ z ∈ g, z.idx = i ∧ z.dom x) ↔
        ((L k.val).rows i).dom x ∧ ¬ R.Removed k i x) ∧
      (∀ z ∈ g, ∀ w ∈ g, z.idx = w.idx → ∀ x, z.dom x → w.dom x → z = w) ∧
      (∀ z ∈ g, (∀ x, ¬ R.Removed k z.idx x) → z.dom = ((L k.val).rows z.idx).dom) := by
  let ls := (R.jobs k).flatMap fun w => [(w,false),(w,true)]
  have ln : ls.length = 2*(R.jobs k).length := by
    unfold ls
    generalize R.jobs k = l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,
        List.length_nil,ih]; omega
  let loc := fun a : B.Work × Bool => idx k a.1 a.2
  let I := fun (a : B.Work × Bool) (x : X) =>
    Uses k a.1 a.2 ∧ ∃ t, R.region k a.1 t ∧ coord k a.1 a.2 t = x
  have cv : ∀ a ∈ ls, ConvexI (I a) := by
    intro a _ x y z hx hz xy yz
    exact ⟨hx.1,(R.chart k a.1 a.2).full hx.2 hz.2 xy yz⟩
  have eq (i : Fin N) (x : X) :
      (∃ a ∈ ls, loc a = i ∧ I a x) ↔ R.Removed k i x := by
    constructor
    · rintro ⟨a,_,e,u,t,h,f⟩
      exact ⟨a.1,a.2,t,u,h,e,f⟩
    · rintro ⟨w,r,t,u,h,e,f⟩
      refine ⟨(w,r),List.mem_flatMap.mpr ⟨w,(R.job_iff k w).mpr ⟨t,h⟩,?_⟩,e,u,t,h,f⟩
      cases r <;> simp
  obtain ⟨g,n,b,h,d,f⟩ := gap_cover (fun i => ((L k.val).rows i).dom)
    (fun i => ((L k.val).rows i).convex) ls loc I cv
  rw [ln] at b
  exact ⟨g,n,b,fun i x => (h i x).trans (and_congr_right fun _ => not_congr (eq i x)),d,
    fun z hz g => f z hz (fun x a => g x ((eq z.idx x).mp a))⟩

noncomputable def gaps := (R.complement k).choose
abbrev Gap := {z // z ∈ R.gaps k}
abbrev Addr := Sum B.Work (R.Gap k)

theorem untouched (z : R.Gap k) {x : X} (h : z.val.dom x) :
    ((L k.val).rows z.val.idx).dom x ∧ ¬ R.Removed k z.val.idx x :=
  ((R.complement k).choose_spec.2.2.1 _ _).mp ⟨z.val,z.property,rfl,h⟩

theorem all_addresses :
    ∃ l : List (R.Addr k), l.Nodup ∧
      l.length ≤ size (L k.val) + 3 * (R.jobs k).length ∧
      (∀ w, Sum.inl w ∈ l ↔ ∃ t, R.region k w t) ∧
      ∀ z, Sum.inr z ∈ l := by
  let raw : List (R.Addr k) :=
    (R.jobs k).map Sum.inl ++ (R.gaps k).attach.map Sum.inr
  obtain ⟨l,nd,b,e⟩ := Marked.trim raw
  refine ⟨l,nd,?_,?_,?_⟩
  · simp only [raw,List.length_append,List.length_map,List.length_attach] at b
    have u : (R.gaps k).length ≤ size (L k.val) + 2*(R.jobs k).length :=
      (R.complement k).choose_spec.2.1
    omega
  · intro w
    rw [e,← R.job_iff k w]
    simp [raw]
  · intro z
    exact (e _).mpr (List.mem_append_right _ (List.mem_map.mpr ⟨z,List.mem_attach ..,rfl⟩))

noncomputable def addresses := (R.all_addresses k).choose

theorem addr_bound :
    (R.addresses k).length ≤ size (L k.val) + 3*(R.active.length + R.D.keys.length) :=
  Nat.le_trans (R.all_addresses k).choose_spec.2.1
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (R.jobs_bound k)) _)

end MISR.Walk.Overlay.Plan.Round

