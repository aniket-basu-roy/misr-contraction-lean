module
public import RenderNative
public import Lax610153Proofs.MovingBlock
@[expose] public section

/-! A short native restriction may have no literal Lax cycle.
Closure under the coarse blocks forces a full chain through every
moving point. The obstruction already holds in first-row time. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Returns Lax610153.CyclicStrip Lax610153.Bands Lax610153Proofs
open MISR.Walk.Overlay.Cyclic

variable {s : ℕ} {h : ℝ ≃o ℝ} {n : ℝ → ℤ} {r : Fin s} {U : Set ℝ} {x y : ℝ}

/-- An orbit of s distinct points in the very same block passes through x.
The first point can precede x, including in a decreasing moving component. -/
theorem orbit_through (num : Numbering h n) (r : Fin s) (moves : h x ≠ x) :
    ∃ a : ℝ, ∃ j < s, h^[j] a = x ∧
      (∀ i < s, h^[i] a ∈ block h n s r x) ∧
      Set.InjOn (fun i : ℕ => h^[i] a) (Set.Iio s) := by
  obtain ⟨I,_,apart,cover,next,_,_⟩ := moving_block_rows num r moves
  obtain ⟨j,hj,hx⟩ := (cover x).mp (block_partition_at r x).1
  have rewind : ∀ l < s, ∀ z ∈ I l, ∃ a ∈ I 0, h^[l] a = z := by
    intro l
    induction l with
    | zero => exact fun _ z hz => ⟨z,hz,rfl⟩
    | succ l ih =>
      intro hl z hz
      rw [← next _ hl] at hz
      obtain ⟨u,hu,rfl⟩ := hz
      obtain ⟨a,ha,eq⟩ := ih (by omega) u hu
      exact ⟨a,ha,by rw [Function.iterate_succ_apply',eq]⟩
  obtain ⟨a,ha,eq⟩ := rewind j hj x hx
  have row (i : ℕ) (hi : i < s) : h^[i] a ∈ I i := by
    induction i with
    | zero => exact ha
    | succ i ih =>
      rw [Function.iterate_succ_apply',← next _ hi]
      exact Set.mem_image_of_mem _ (ih (by omega))
  refine ⟨a,j,hj,eq,fun i hi => (cover _).mpr ⟨i,hi,row i hi⟩,?_⟩
  intro i hi l hl e
  by_contra ne
  change h^[i] a = h^[l] a at e
  exact Set.disjoint_left.mp (apart _ _ hi hl ne) (row i hi) (by rw [e]; exact row l hl)

theorem closed_orbit (num : Numbering h n) (closed : ∀ z ∈ U, block h n s r z ⊆ U)
    (hx : x ∈ U) (moves : h x ≠ x) :
    ∃ a : ℝ, ∃ j < s, h^[j] a = x ∧
      (∀ i < s, h^[i] a ∈ U) ∧ Set.InjOn (fun i : ℕ => h^[i] a) (Set.Iio s) := by
  obtain ⟨a,j,hj,e,g,d⟩ := orbit_through num r moves
  exact ⟨a,j,hj,e,fun i hi => closed _ hx (g i hi),d⟩

/-- A point with no predecessor in the base is necessarily the first
point of its orbit in the block, so all s forward iterates must fit. -/
theorem first_orbit (num : Numbering h n) (closed : ∀ z ∈ U, block h n s r z ⊆ U)
    (hx : x ∈ U) (before : ∀ z ∈ U, h z ≠ x) :
    ∀ i < s, h^[i] x ∈ U := by
  obtain ⟨a,j,hj,e,g,_⟩ := closed_orbit num closed hx (before _ hx)
  cases j with
  | zero => change a = x at e; exact e ▸ g
  | succ j =>
    rw [Function.iterate_succ_apply'] at e
    exact (before _ (g j (by omega)) e).elim

theorem isolated_turn (num : Numbering h n) (closed : ∀ z ∈ U, block h n s r z ⊆ U)
    (hx : x ∈ U) (before : ∀ z ∈ U, h z ≠ x) (step : h x = y) (after : h y ∉ U) :
    s ≤ 2 := by
  by_contra! bad
  apply after
  rw [← step]
  exact first_orbit num closed hx before 2 bad

/-- Even just agreeing with the required turns x ↦ x+1 for 0 ≤ x < 1
forces a contradiction. There is no restriction on the proposed
extension outside [0,1). -/
theorem clipped_width (num : Numbering h n) (closed : ∀ z ∈ U, block h n s r z ⊆ U)
    (base : U = Set.Ico (0 : ℝ) 2) (shift : ∀ z ∈ Set.Ico (0 : ℝ) 1, h z = z+1) :
    s ≤ 2 := by
  subst U
  have zero : h 0 = 1 := (shift 0 ⟨le_rfl,zero_lt_one⟩).trans (zero_add _)
  apply isolated_turn num closed (x:=0) ⟨le_rfl,by norm_num⟩ _ zero
  · intro step
    have low : 1 < h 1 := zero.symm.trans_lt (h.strictMono zero_lt_one)
    let z := h 1 - 1
    have hz : z ∈ Set.Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr low.le,by
      have := step.2
      unfold z
      linarith⟩
    have same : h z = h 1 := (shift z hz).trans (sub_add_cancel _ _)
    exact hz.2.ne (h.injective same)
  · intro z hz
    exact ne_of_gt (zero_lt_one.trans_le (zero.symm.trans_le (h.monotone hz.1)))

theorem regular_clipped {C : Cycle s} (reg : Regular C)
    (base : time '' C.base = Set.Ico (0 : ℝ) 2)
    (shift : ∀ z ∈ Set.Ico (0 : ℝ) 1, C.h z = z+1) (large : 3 ≤ s) : False :=
  (Nat.not_succ_le_self 2) (large.trans (clipped_width reg.numbering reg.blocks base shift))

theorem ReturnData.no_clipped {m i : ℕ} {S : Physical} {D : Book m i S}
    (d : ReturnData s D) (base : time '' starts S = Set.Ico (0 : ℝ) 2)
    (shift : ∀ z ∈ Set.Ico (0 : ℝ) 1, d.h z = z+1) (large : 3 ≤ s) : False :=
  (Nat.not_succ_le_self 2) (large.trans (clipped_width d.numbering d.blocks base shift))

/-- Any nonempty native list rendered by a whole regular cycle of width at least
three must contain two composable turns, possibly at a fixed point. -/
theorem ReturnData.two_turns {m i : ℕ} {S : Physical} {D : Book m i S}
    (d : ReturnData s D) (large : 3 ≤ s) (live : ∃ t, S.dom t) :
    ∃ u v w, S.dom u ∧ S.dom v ∧ S.dom w ∧ D.turn (forward S u S.d,S.entry v 0) ∧
      D.turn (forward S v S.d,S.entry w 0) := by
  obtain ⟨t,ht⟩ := live
  have hx : S.level 0 t ∈ time '' starts S := ⟨_,⟨t,ht,rfl⟩,rfl⟩
  by_cases fix : d.h (S.level 0 t) = S.level 0 t
  · exact ⟨t,t,t,ht,ht,ht,d.turn _ _ ht ht fix.symm,d.turn _ _ ht ht fix.symm⟩
  obtain ⟨a,_,_,_,stay,_⟩ := closed_orbit d.numbering d.blocks hx fix
  have ha : a ∈ time '' starts S := stay 0 (by omega)
  have hb : d.h a ∈ time '' starts S := stay 1 (by omega)
  have hc : d.h (d.h a) ∈ time '' starts S := stay 2 (by omega)
  obtain ⟨_,⟨u,hu,rfl⟩,e⟩ := ha
  obtain ⟨_,⟨v,hv,rfl⟩,f⟩ := hb
  obtain ⟨_,⟨w,hw,rfl⟩,g⟩ := hc
  exact ⟨u,v,w,hu,hv,hw,d.turn u v hu hv (f.trans (congrArg d.h e.symm)),
    d.turn v w hv hw (g.trans (congrArg d.h f.symm))⟩

/-- Even letting the proposed global map choose its own turns cannot help
if every allowed native turn advances time by one and the base is [0,2). -/
theorem ReturnData.no_short_graph {m i : ℕ} {S : Physical} {D : Book m i S}
    (d : ReturnData s D) (base : time '' starts S = Set.Ico (0 : ℝ) 2)
    (graph : ∀ u v, S.dom u → S.dom v →
      D.turn (forward S u S.d,S.entry v 0) → S.level 0 v = S.level 0 u + 1)
    (large : 3 ≤ s) : False := by
  have zero : (0:ℝ) ∈ time '' starts S := by rw [base]; exact ⟨le_rfl,by norm_num⟩
  obtain ⟨_,⟨t,ht,_⟩,_⟩ := zero
  obtain ⟨u,v,w,hu,hv,hw,uv,vw⟩ := d.two_turns large ⟨t,ht⟩
  have lo : S.level 0 u ∈ time '' starts S := ⟨_,⟨u,hu,rfl⟩,rfl⟩
  have hi : S.level 0 w ∈ time '' starts S := ⟨_,⟨w,hw,rfl⟩,rfl⟩
  rw [base] at lo hi
  linarith [lo.1,hi.2,graph u v hu hv uv,graph v w hv hw vw]

end MISR.Integration.Destination.Native.Render
