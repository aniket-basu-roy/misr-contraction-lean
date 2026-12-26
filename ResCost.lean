module
public import ResInherited
@[expose] public section
namespace MISR.Integration.Destination.Native.Reseal
open Lax610153.Groups Lax610153.TimeRanges
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
variable {M N : ℕ} {mate : Tick → Option Tick} {L : ℕ → Space N mate}

def Limit (M : ℕ) (L : ℕ → Space N mate) : Prop :=
  ∀ v : Fin M, ∀ j, ((L v.val).rows j).cyclic = true →
    (∃ t, ((L v.val).rows j).dom t) → ((L v.val).rows j).d + 1 ≤ 2^M

theorem primitive_available  (v : Fin M) (j : Fin N) (u : ℝ)
    (hu : ((L v.val).rows j).dom u)
    (book : ((L v.val).rows j).cyclic = true →
      ∃ b : Book M v.val ((L v.val).rows j), b.Native (L v.val) j) :
    oldOffers L v.val (rowWord (matchOf mate) (((L v.val).rows j).entry u)
      ((L v.val).rows j).d) := by
  cases h : ((L v.val).rows j).cyclic with
  | false => exact .inr (.inl ⟨j,h,u,hu,false,[],[],by simp [outward]⟩)
  | true =>
    obtain ⟨b,stored⟩ := book h
    let S := (L v.val).rows j
    let w := rowWord (matchOf mate) (S.entry u) S.d
    have inside (e : Edge (Set Cell) ℝ) (he : e ∈ w) : InRow S (fun _ => True) e := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
      exact ⟨u,trivial,hu,i,List.mem_range.mp hi,.inl ⟨rfl,rfl⟩⟩
    apply b.native_offer stored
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

private theorem sumCap {I : Type} {l : List I} {f g : I → Nat} {a : Nat}
    (h : ∀ i ∈ l, f i ≤ a*g i) : (l.map f).sum ≤ a*(l.map g).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (h i List.mem_cons_self)
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem strip_cap  (built : Staggered (Set Cell) ℝ M (oldOffers L))
    (v : Fin M) (j : Fin N) (u : ℝ) (hu : ((L v.val).rows j).dom u)
    (book : ((L v.val).rows j).cyclic = true →
      ∃ b : Book M v.val ((L v.val).rows j), b.Native (L v.val) j) :
    ((L v.val).rows j).d + 1 ≤ 2^(M-1) := by
  let V : Versions M := ⟨1, fun _ => v.val, by intro a b ha hb _; omega,fun _ _ => v.isLt⟩
  have h := built.bound V _ (show 0 < 1 by decide) (fun _ _ => primitive_available v j u hu book)
  simpa only [V,rowWord,List.length_map,List.length_range] using h

theorem cost (l : Limit M L) (built : Staggered (Set Cell) ℝ M (oldOffers L)) :
    primitiveRows M L ≤ 2^M * Plan.Round.total M L := by
  apply sumCap
  intro v _
  let G := L v.val
  let indices := liveIndices (fun j => (G.rows j).dom)
  have h : ∀ j ∈ indices, (G.rows j).d+1 ≤ 2^M*(fun _ : Fin N => 1) j := by
    intro j hj
    obtain ⟨u,hu⟩ := (mem_liveIndices (fun j => (G.rows j).dom) j).mp hj
    rw [Nat.mul_one]
    by_cases eq : ((L v.val).rows j).cyclic = true
    · exact l v j eq ⟨u,hu⟩
    · exact (strip_cap built v j u hu (fun p => (eq p).elim)).trans
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have one (l : List (Fin N)) : (l.map (fun _ => 1 : Fin N → Nat)).sum = l.length := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp [Nat.add_comm]
  change (indices.map (fun j => (G.rows j).d+1)).sum ≤ 2^M*indices.length
  have b := sumCap (l:=indices) (f:=fun j => (G.rows j).d+1) (g:=fun _ => 1)
    (a:=2^M) h
  rw [one] at b
  exact b

theorem Limit.pack {J : Type} {B : Plan J ℝ M L} (lim : Limit M L)
    (R : Plan.Round B) (U : Plan.Round.Displays B)
    {z : ℕ} (out : ℕ → Space z R.next) (h : R.Packed (R.table U) out)
    (hist : Staggered (Set Cell) ℝ M (oldOffers out)) : Limit M out := by
  intro v j cyc live
  rcases R.loop_source U out h v j cyc live with
    ⟨q,c,d,r,_⟩ | ⟨a,hk,keep,r,p⟩
  · rw [r]; exact lim v q c d
  · obtain ⟨t,ht⟩ := live
    exact (strip_cap hist v j t ht (fun _ => R.native_cycle a v hk U out keep j r p)).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
end MISR.Integration.Destination.Native.Reseal
