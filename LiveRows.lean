module
public import CyclicHistory
public import ImprovedInstallation
@[expose] public section

/-! The count uses every live primitive row, including rows with no actual mark. -/
namespace MISR.Integration
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open Lean.Grind
variable {P X : Type} [LE X] [LT X] {N M : Nat}
    {mate : Copy P X → Option (Copy P X)} {L : Nat → Layer X P X N mate}

/-- An entire primitive list is available at every live parameter, including in
a cyclic strip. This uses the cold-edge clause of the book, not an assumption
of unrestricted trips around the cycle. -/
theorem primitive_available (D : Catalog M L) (v : Fin M) (j : Fin N) (u : X)
    (hu : ((L v.val).rows j).dom u) :
    oldOffers L v.val (rowWord (matchOf mate) (((L v.val).rows j).entry u)
      ((L v.val).rows j).d) := by
  cases h : ((L v.val).rows j).cyclic with
  | false => exact .inr (.inl ⟨j,h,u,hu,false,[],[],by simp [outward]⟩)
  | true =>
    let r : Live (L v.val) := ⟨j,h,u,hu⟩
    let b := D.book v r
    let S := (L v.val).rows j
    let w := rowWord (matchOf mate) (S.entry u) S.d
    have inside (e : Edge P X) (he : e ∈ w) : InRow S (fun _ => True) e := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      exact ⟨u,trivial,hu,i,List.mem_range.mp hi,.inl ⟨rfl,rfl⟩⟩
    apply b.native_offer (D.stored v r)
    refine ⟨?_,fun e he => .inl (inside e he),.inl ?_⟩
    · exact switches_of_follows (M:=matchOf mate)
        (outward_follows (M:=matchOf mate) (c:=S.entry u) flip_flip
          ((L v.val).links j u hu) false)
    · change hits b.F w ≤ 1
      by_cases hh : 0 < hits b.F w
      · obtain ⟨x,e,y,eq,_,hot,_⟩ := first_hit hh
        have cold := b.cold e (inside e (by rw [eq]; simp))
        rw [cold] at hot
        contradiction
      · omega

noncomputable def rowsAt (G : Layer X P X N mate) : Nat :=
  ((liveIndices (fun j => (G.rows j).dom)).map fun j => (G.rows j).d + 1).sum

noncomputable def primitiveRows (M : Nat) (L : Nat → Layer X P X N mate) : Nat :=
  ((List.finRange M).map fun v => rowsAt (L v.val)).sum

private theorem sumCap {I : Type} {l : List I} {f g : I → Nat} {a : Nat}
    (h : ∀ i ∈ l, f i ≤ a*g i) : (l.map f).sum ≤ a*(l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h i List.mem_cons_self)
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

variable [Std.IsLinearOrder X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]

theorem strip_cap (D : Catalog M L) (built : Staggered P X M (oldOffers L))
    (v : Fin M) (j : Fin N) (u : X) (hu : ((L v.val).rows j).dom u) :
    ((L v.val).rows j).d + 1 ≤ 2^(M-1) := by
  let V : Versions M := ⟨1, fun _ => v.val, by intro a b ha hb _; omega,fun _ _ => v.isLt⟩
  have h := built.bound V _ (show 0 < 1 by decide) (fun _ _ => primitive_available D v j u hu)
  simpa only [V,rowWord,List.length_map,List.length_range] using h

theorem rows_cap (D : Catalog M L) (built : Staggered P X M (oldOffers L)) :
    primitiveRows M L ≤ 2^(M-1) * Plan.Round.total M L := by
  apply sumCap
  intro v _
  let G := L v.val
  let indices := liveIndices (fun j => (G.rows j).dom)
  have h : ∀ j ∈ indices, (G.rows j).d+1 ≤ 2^(M-1)*(fun _ : Fin N => 1) j := by
    intro j hj
    obtain ⟨u,hu⟩ := (mem_liveIndices (fun j => (G.rows j).dom) j).mp hj
    rw [Nat.mul_one]
    exact strip_cap D built v j u hu
  have one (l : List (Fin N)) : (l.map (fun _ => 1 : Fin N → Nat)).sum = l.length := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih,Nat.add_comm]
  change (indices.map (fun j => (G.rows j).d+1)).sum ≤ 2^(M-1)*indices.length
  have b := sumCap (l:=indices) (f:=fun j => (G.rows j).d+1) (g:=fun _ => 1)
    (a:=2^(M-1)) h
  rw [one] at b
  exact b

/-- A per-scale witness with no row-growth assumption. The initial
transfer, the list counts and the link to the terminal layer are explicit. -/
structure Rebuild (P X : Type) [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] [OrderedRing X] (k q b r : Nat) where
  N : Nat
  mate : Copy P X → Option (Copy P X)
  layers : Nat → Layer X P X N mate
  catalog : Catalog (m k) layers
  history : Staggered P X (m k) (oldOffers layers)
  t : Nat
  stop : t ≤ rounds (m k)
  S : Nat → Nat
  pending : Nat → Nat
  pad : Nat
  initial : pad + S 0 + pending 0 ≤ 2^(30*m k)*(q+b)
  data : ∀ i, i < t → Counts (m k) (S i) (pending i) (S (i+1)) (pending (i+1))
  finalCount : Plan.Round.total (m k) layers ≤ S t
  output : r ≤ pad + primitiveRows (m k) layers

theorem Rebuild.growth {k q b r : Nat} (w : Rebuild P X k q b r) (hk : 0 < k) :
    r ≤ c k * (q+b) := by
  apply contraction_scale hk w.stop w.pad w.S w.pending w.initial w.data
  have a := Nat.le_trans (rows_cap w.catalog w.history)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) w.finalCount)
  have hp : w.pad ≤ 2^(m k)*w.pad := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  rw [Nat.mul_add,Nat.mul_add]
  exact Nat.le_trans w.output (Nat.le_trans (Nat.add_le_add hp a) (Nat.le_add_right _ _))

end MISR.Integration
