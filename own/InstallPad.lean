module
public import InstallGap

/-! # Common finite index bound for the next overlay

No inhabitedness of panels or levels is assumed. Use the largest layer
as the source of dummy row data. All padding has empty parameter domain
and no cyclic permissions. It contributes zero to the live count.
-/
@[expose] public section
namespace MISR.Walk.Overlay
variable {X P : Type} [LE X] {m n M : Nat} {mate : Copy P X → Option (Copy P X)}

namespace Layer

def blank (T : Strip X P X) : Strip X P X where
  dom := fun _ => False
  convex := fun _ _ _ h => h.elim
  d := T.d
  panel := T.panel
  level := T.level
  port := T.port
  oriented := fun _ _ => Or.inl (fun _ _ h => h.elim)
  inject := fun _ _ _ _ h => h.elim
  image := by rintro _ _ _ _ _ ⟨_,h,_⟩; contradiction
  cyclic := false

variable (L : Layer X P X n mate) (seed : Fin M → Strip X P X)

def padRows (i : Fin M) : Strip X P X :=
  if h : i.val < n then L.rows ⟨i.val,h⟩ else blank (seed i)

theorem padRows_live {i : Fin M} {x : X} (h : (L.padRows seed i).dom x) :
    ∃ j, i.val = j.val ∧ L.padRows seed i = L.rows j := by
  by_cases b : i.val < n
  · exact ⟨⟨i.val,b⟩,rfl,by rw [padRows,dite_eq_left b]⟩
  · rw [padRows,dite_eq_right b] at h
    exact False.elim h

def pad : Layer X P X M mate where
  rows := L.padRows seed
  separate := by
    intro i r j q x y ir jq ix jy diff
    obtain ⟨a,ia,h⟩ := L.padRows_live seed ix
    obtain ⟨b,jb,g⟩ := L.padRows_live seed jy
    rw [h] at ir ix
    rw [g] at jq jy
    rw [h,g]
    apply L.separate a r b q x y ir jq ix jy
    exact diff.imp (fun ne same => ne (Fin.ext (ia.trans ((congrArg Fin.val same).trans jb.symm)))) id
  links := by
    intro i u hu
    obtain ⟨j,_,h⟩ := L.padRows_live seed hu
    rw [h] at hu ⊢
    exact L.links _ _ hu
  cyclicWords := fun i =>
    if h : i.val < n then L.cyclicWords ⟨i.val,h⟩ else fun _ => False

theorem pad_live {i : Fin M} {x : X} (h : ((L.pad seed).rows i).dom x) :
    ∃ j : Fin n, i.val = j.val ∧ (L.pad seed).rows i = L.rows j ∧
      (L.pad seed).cyclicWords i = L.cyclicWords j := by
  obtain ⟨j,same,rows⟩ := L.padRows_live seed h
  have lt : i.val < n := same.symm ▸ j.isLt
  refine ⟨j,same,rows,?_⟩
  change (if h : i.val < n then L.cyclicWords ⟨i.val,h⟩ else fun _ => False) = _
  rw [dite_eq_left lt,show (⟨i.val,lt⟩ : Fin n) = j from Fin.ext same]

theorem pad_includes (le : n ≤ M) (j : Fin n) :
    (L.pad seed).rows (j.castLE le) = L.rows j ∧
    (L.pad seed).cyclicWords (j.castLE le) = L.cyclicWords j := by
  simp [pad,padRows,Fin.castLE,j.isLt]

theorem pad_bound (le : n ≤ M) :
    liveCount (fun i => ((L.pad seed).rows i).dom) ≤ n := by
  let s := fun i => ((L.pad seed).rows i).dom
  have nd : (liveIndices s).Nodup := (List.nodup_finRange M).sublist List.filter_sublist
  have sub : liveIndices s ⊆ (List.finRange n).map (fun j => j.castLE le) := by
    intro i hi
    obtain ⟨x,hx⟩ := (mem_liveIndices _ i).mp hi
    obtain ⟨j,ij,_⟩ := L.pad_live seed hx
    exact List.mem_map.mpr ⟨j,List.mem_finRange _,Fin.ext ij.symm⟩
  exact Nat.le_trans (nd.length_le_of_subset sub)
    (by simp)

theorem pad_covered (le : n ≤ M) (v : P × X) :
    (L.pad seed).covered v ↔ L.covered v := by
  constructor
  · rintro ⟨i,r,u,ir,hu,hv⟩
    obtain ⟨j,_,eq,_⟩ := L.pad_live seed hu
    rw [eq] at ir hu hv
    exact ⟨j,r,u,ir,hu,hv⟩
  · rintro ⟨j,r,u,h⟩
    refine ⟨j.castLE le,r,u,?_⟩
    unfold rowAt
    rw [(L.pad_includes seed le j).1]
    exact h

theorem pad_pathOnly (le : n ≤ M) (v : P × X) :
    (L.pad seed).pathOnly v ↔ L.pathOnly v := by
  constructor
  · intro h j r u hr
    rw [← (L.pad_includes seed le j).1]
    apply h _ r u
    unfold rowAt
    rw [(L.pad_includes seed le j).1]
    exact hr
  · intro h i r u hr
    obtain ⟨j,_,eq,_⟩ := L.pad_live seed hr.2.1
    unfold rowAt at hr
    rw [eq] at hr ⊢
    exact h _ r u hr

end Layer

theorem pad_layers (J : Fin m → Nat) (L' : (k : Fin m) → Layer X P X (J k) mate)
    (res : Fin m) :
    ∃ M, ∃ out : Nat → Layer X P X M mate, ∀ k : Fin m,
      liveCount (fun i => ((out k.val).rows i).dom) ≤ J k ∧
      (∀ v, (out k.val).covered v ↔ (L' k).covered v) ∧
      (∀ v, (out k.val).pathOnly v ↔ (L' k).pathOnly v) ∧
      (∀ i, ∃ j, (out k.val).rows j = (L' k).rows i ∧
        (out k.val).cyclicWords j = (L' k).cyclicWords i) ∧
      (∀ i, (∃ x, ((out k.val).rows i).dom x) → ∃ j, (out k.val).rows i = (L' k).rows j ∧
        (out k.val).cyclicWords i = (L' k).cyclicWords j) := by
  obtain ⟨b,upper,_⟩ := first_max (Nat.zero_lt_of_lt res.isLt) J
  let seed := (L' b).rows
  let pick := fun i : Nat => if h : i < m then (⟨i,h⟩ : Fin m) else res
  refine ⟨J b,fun i => (L' (pick i)).pad seed,fun k => ?_⟩
  have pk : pick k.val = k := by simp [pick,k.isLt]
  dsimp only
  rw [pk]
  exact ⟨(L' k).pad_bound seed (upper k),(L' k).pad_covered seed (upper k),
    (L' k).pad_pathOnly seed (upper k),fun i =>
      ⟨i.castLE (upper k),(L' k).pad_includes seed (upper k) i⟩,
    fun _ h => by
      obtain ⟨_,hx⟩ := h
      obtain ⟨j,_,e⟩ := (L' k).pad_live seed hx
      exact ⟨j,e⟩⟩

end MISR.Walk.Overlay
