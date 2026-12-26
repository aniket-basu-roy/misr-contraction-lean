module
public import NativeBridge
@[expose] public section

namespace MISR.Integration.Destination
open MISR.Walk MISR.Walk.Overlay Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks
open scoped Classical
abbrev Space (n : ℕ) (mate : Tick → Option Tick) := Layer ℝ (Set Cell) ℝ n mate
variable {n p : ℕ} {mate : Tick → Option Tick}

def Owns (G : Space n mate) (D : Set Tick) : Prop :=
  ∀ x : Tick, x ∈ D ↔ ∃! i : Fin n × ℕ × ℝ, G.rowAt i.1 i.2.1 i.2.2 x.1

theorem uniqueRows (G : Space n mate) {D : Set Tick}
    (h : ∀ x : Tick, G.covered x.1 ↔ x ∈ D) : Owns G D := by
  intro x
  rw [← h]
  constructor
  · rintro ⟨i,j,t,r⟩
    refine ⟨(i,j,t),r,?_⟩
    rintro ⟨a,b,u⟩ q
    obtain ⟨e,f,g⟩ := G.row_unique q r
    exact Prod.ext e (Prod.ext f g)
  · rintro ⟨⟨i,j,t⟩,r,_⟩
    exact ⟨i,j,t,r⟩

def Apart (G : Space n mate) (R : Space p mate) : Prop :=
  ∀ x, G.covered x → R.covered x → False

variable {G : Space n mate} {R : Space p mate} (d : Apart G R)

noncomputable def merge (d : Apart G R) : Space (n+p) mate where
  rows := Fin.addCases G.rows R.rows
  cyclicWords := Fin.addCases G.cyclicWords R.cyclicWords
  links := by
    apply Fin.addCases
    · intro i
      simp only [Fin.addCases_left]
      exact G.links i
    · intro i
      simp only [Fin.addCases_right]
      exact R.links i
  separate := by
    apply Fin.addCases
    · intro s i
      apply Fin.addCases
      · intro t k u v
        simp only [Fin.addCases_left]
        intro hi hk hu hv ne
        exact G.separate s i t k u v hi hk hu hv
          (ne.imp (fun h e => h (congrArg _ e)) id)
      · intro t k u v
        simp only [Fin.addCases_left,Fin.addCases_right]
        intro hi hk hu hv _ eq
        exact d _ ⟨s,i,u,hi,hu,eq⟩ ⟨t,k,v,hk,hv,rfl⟩
    · intro s i
      apply Fin.addCases
      · intro t k u v
        simp only [Fin.addCases_left,Fin.addCases_right]
        intro hi hk hu hv _ eq
        exact d _ ⟨t,k,v,hk,hv,rfl⟩ ⟨s,i,u,hi,hu,eq⟩
      · intro t k u v
        simp only [Fin.addCases_right]
        intro hi hk hu hv ne
        exact R.separate s i t k u v hi hk hu hv
          (ne.imp (fun h e => h (congrArg _ e)) id)

theorem splitExists (Q : Fin (n+p) → Prop) :
    (∃ a, Q a) ↔ (∃ i : Fin n, Q (i.castAdd p)) ∨ (∃ j : Fin p, Q (j.natAdd n)) := by
  constructor
  · rintro ⟨a,h⟩
    revert h
    refine Fin.addCases (m:=n) (n:=p)
      (motive:=fun a => Q a → (∃ i, Q (i.castAdd p)) ∨ (∃ j, Q (j.natAdd n)))
      (fun i e => .inl ⟨i,e⟩) (fun j e => .inr ⟨j,e⟩) a
  · rintro (⟨i,h⟩|⟨i,h⟩) <;> exact ⟨_,h⟩

theorem merge_covered (x : Set Cell × ℝ) :
    (merge d).covered x ↔ G.covered x ∨ R.covered x := by
  unfold Layer.covered
  rw [splitExists]
  simp only [Layer.rowAt,merge,Fin.addCases_left,Fin.addCases_right]

theorem merge_offer (w : Word Tick) :
    (merge d).offer w ↔ G.offer w ∨ R.offer w := by
  unfold Layer.offer Layer.pathOffer Layer.loopOffer
  rw [splitExists (n:=n) (p:=p), splitExists (n:=n) (p:=p)]
  simp only [Layer.touches,Layer.rowAt,merge,Fin.addCases_left,Fin.addCases_right]
  exact (show ∀ A B C D E : Prop, (A ∨ (B ∨ C) ∨ (D ∨ E)) ↔
    (A ∨ B ∨ D) ∨ (A ∨ C ∨ E) by tauto) _ _ _ _ _

theorem merge_edge (x y : Tick) :
    (merge d).Primitive x y ↔ G.Primitive x y ∨ R.Primitive x y := by
  unfold Layer.Primitive
  rw [splitExists]
  simp only [merge,Fin.addCases_left,Fin.addCases_right]

private theorem live_merge :
    liveIndices (fun j => ((merge d).rows j).dom) =
      (liveIndices (fun j => (G.rows j).dom)).map (Fin.castAdd p) ++
      (liveIndices (fun j => (R.rows j).dom)).map (Fin.natAdd n) := by
  have eq : List.finRange (n+p) = (List.finRange n).map (Fin.castAdd p) ++
      (List.finRange p).map (Fin.natAdd n) := by
    have h := List.ofFn_add (n:=n) (m:=p) (f:=fun i => i)
    simp only [List.ofFn_eq_map,List.map_id_fun'] at h
    exact h
  unfold liveIndices
  rw [eq,List.filter_append]
  simp only [List.filter_map,Function.comp_def,merge,Fin.addCases_left,Fin.addCases_right]

theorem merge_size :
    Plan.Round.size (merge d) = Plan.Round.size G + Plan.Round.size R := by
  simp only [Plan.Round.size,liveCount,live_merge,List.length_append,List.length_map]

theorem merge_rows :
    rowsAt (merge d) = rowsAt G + rowsAt R := by
  unfold rowsAt
  rw [live_merge,List.map_append,List.sum_append]
  simp only [List.map_map,Function.comp_def,merge,Fin.addCases_left,Fin.addCases_right]

end MISR.Integration.Destination
