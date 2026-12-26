module
public import ZoneRank
@[expose] public section

/-! Give each zone a label in Fin s by the coarse ranks it contains.
A zone spanning at least three ranks receives a strictly interior label.
All other zones receive their first rank. This permits arbitrary many
disjoint zones, including singletons and clipped half-open intervals. -/
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs

namespace Compress
open scoped Classical
variable {Z : Set (Set ℝ)} {U V : Set ℝ} {x y : ℝ}

noncomputable def blockAt (Z : Set (Set ℝ)) (x : ℝ) : Set ℝ :=
  if h : ∃ z ∈ Z, x ∈ z then h.choose else {x}

theorem inside (Z : Set (Set ℝ)) (x : ℝ) : x ∈ blockAt Z x := by
  rw [blockAt]
  split
  · rename_i h
    exact h.choose_spec.2
  · exact Set.mem_singleton _

theorem either (Z : Set (Set ℝ)) (x : ℝ) :
    blockAt Z x ∈ Z ∨ blockAt Z x = {x} := by
  rw [blockAt]
  split
  · rename_i h
    exact .inl h.choose_spec.1
  · exact .inr rfl

theorem subset (sub : ∀ z ∈ Z, z ⊆ U) (hx : x ∈ U) : blockAt Z x ⊆ U := by
  rcases either Z x with h|h
  · exact sub _ h
  · rw [h]; exact Set.singleton_subset_iff.mpr hx

theorem convex (conv : ∀ z ∈ Z, z.OrdConnected) (x : ℝ) :
    (blockAt Z x).OrdConnected := by
  rcases either Z x with h|h
  · exact conv _ h
  · rw [h]; exact Set.ordConnected_singleton

variable (apart : ∀ z ∈ Z, ∀ u ∈ Z, ∀ x ∈ z, x ∈ u → z = u)
include apart

theorem block_eq (hz : U ∈ Z) (hx : x ∈ U) : blockAt Z x = U := by
  have h : ∃ z ∈ Z, x ∈ z := ⟨U,hz,hx⟩
  rw [blockAt,dif_pos h]
  exact apart _ h.choose_spec.1 _ hz _ h.choose_spec.2 hx

theorem agree (hy : y ∈ blockAt Z x) : blockAt Z y = blockAt Z x := by
  rcases either Z x with h|h
  · exact block_eq apart h hy
  · have eq : y = x := by rw [h] at hy; exact hy
    rw [eq]

theorem order (conv : ∀ z ∈ Z, z.OrdConnected) (le : x ≤ y)
    (ne : blockAt Z x ≠ blockAt Z y) {u v : ℝ}
    (hu : u ∈ blockAt Z x) (hv : v ∈ blockAt Z y) : u ≤ v := by
  have low : x ≤ v := by
    by_contra! h
    exact ne (agree apart ((convex conv y).out hv (inside Z y) ⟨h.le,le⟩))
  by_contra! h
  have overlap : v ∈ blockAt Z x := (convex conv x).out (inside Z x) hu ⟨low,h.le⟩
  exact ne ((agree apart overlap).symm.trans (agree apart hv))

omit apart
variable (r : ℝ → ℕ)

def NarrowBand (U : Set ℝ) (j : ℕ) := ∀ x ∈ U, j ≤ r x ∧ r x ≤ j+1
def Interior (U : Set ℝ) (j : ℕ) := (∃ x ∈ U, r x < j) ∧ ∃ y ∈ U, j < r y

def Bounds (U : Set ℝ) (j : ℕ) :=
  (∃ x ∈ U, r x ≤ j) ∧ (∃ x ∈ U, j ≤ r x) ∧ (NarrowBand r U j ∨ Interior r U j)

theorem chooseLabel (U : Set ℝ) : ∃ j, U.Nonempty → Bounds r U j := by
  by_cases h : U.Nonempty
  · have has : ∃ j, ∃ x ∈ U, r x = j := ⟨_,_,h.choose_spec,rfl⟩
    let l := Nat.find has
    obtain ⟨a,ha,eq⟩ := (show ∃ x ∈ U, r x = l from Nat.find_spec has)
    by_cases wide : ∃ b ∈ U, l+1 < r b
    · obtain ⟨b,hb,lt⟩ := wide
      exact ⟨l+1,fun _ => ⟨⟨a,ha,by omega⟩,⟨b,hb,lt.le⟩,.inr ⟨⟨a,ha,by omega⟩,b,hb,lt⟩⟩⟩
    · refine ⟨l,fun _ => ⟨⟨a,ha,eq.le⟩,⟨a,ha,eq.ge⟩,.inl ?_⟩⟩
      exact fun x hx => ⟨Nat.find_min' has ⟨x,hx,rfl⟩,not_lt.mp fun bad => wide ⟨x,hx,bad⟩⟩
  · exact ⟨0,fun hu => (h hu).elim⟩

variable {r : ℝ → ℕ}

def Before (r : ℝ → ℕ) (A B : Set ℝ) :=
  ∀ x ∈ A, ∀ y ∈ B, r x ≤ r y

theorem label_le {q t : ℕ} (a : Bounds r U q) (b : Bounds r V t)
    (le : Before r U V) : q ≤ t := by
  obtain ⟨u,hu,lo⟩ := a.2.1
  obtain ⟨v,hv,hi⟩ := b.1
  exact lo.trans ((le u hu v hv).trans hi)

theorem separated {q : ℕ} (a : Interior r U q) (b : Bounds r V q)
    (le : Before r U V ∨ Before r V U) : False := by
  rcases le with h|h
  · obtain ⟨u,hu,lo⟩ := a.2
    obtain ⟨v,hv,hi⟩ := b.1
    exact lo.not_ge ((h u hu v hv).trans hi)
  · obtain ⟨u,hu,hi⟩ := a.1
    obtain ⟨v,hv,lo⟩ := b.2.1
    exact hi.not_ge (lo.trans (h v hv u hu))

theorem genuine {q : ℕ} (a : Interior r (blockAt Z x) q) : blockAt Z x ∈ Z := by
  rcases either Z x with h|h
  · exact h
  · rw [h] at a
    obtain ⟨⟨u,hu,lo⟩,v,hv,hi⟩ := a
    rw [Set.mem_singleton_iff] at hu hv
    subst u v
    exact (lo.not_ge hi.le).elim

end Compress

open Compress

theorem firstTiles {s : ℕ} {p : Slice s} (mv : Moving p) (reg : Regular p.1) (Z : Set (Set ℝ))
    (sub : ∀ z ∈ Z, z ⊆ p.2) (conv : ∀ z ∈ Z, z.OrdConnected)
    (apart : ∀ z ∈ Z, ∀ u ∈ Z, ∀ x ∈ z, x ∈ u → z = u) :
    ∃ P : ℝ → ℕ, (MonotoneOn P p.2 ∨ AntitoneOn P p.2) ∧
      (∀ x ∈ p.2, P x < s) ∧ (∀ z ∈ Z, ∀ x ∈ z, ∀ y ∈ z, P x = P y) ∧
      ∀ j, let V := {x ∈ p.2 | P x = j}
           (∃ z ∈ Z, V ⊆ z) ∨ ¬∃ x ∈ V, p.1.h (p.1.h x) ∈ V := by
  obtain ⟨r,mono,cap,step⟩ := mv.rank reg
  choose label bound using chooseLabel r
  let P := fun x => label (blockAt Z x)
  have bnd (x : ℝ) : Bounds r (blockAt Z x) (P x) := bound _ ⟨x,inside Z x⟩
  have inc (h : MonotoneOn r p.2) {x y : ℝ} (hx : x ∈ p.2) (hy : y ∈ p.2)
      (le : x ≤ y) (ne : blockAt Z x ≠ blockAt Z y) :
      Before r (blockAt Z x) (blockAt Z y) := fun _ hu _ hv =>
    h (Compress.subset sub hx hu) (Compress.subset sub hy hv) (Compress.order apart conv le ne hu hv)
  have dec (h : AntitoneOn r p.2) {x y : ℝ} (hx : x ∈ p.2) (hy : y ∈ p.2)
      (le : x ≤ y) (ne : blockAt Z x ≠ blockAt Z y) :
      Before r (blockAt Z y) (blockAt Z x) := fun _ hv _ hu =>
    h (Compress.subset sub hx hu) (Compress.subset sub hy hv) (Compress.order apart conv le ne hu hv)
  refine ⟨P,?_,?_,?_,?_⟩
  · rcases mono with h|h
    · left
      intro x hx y hy le
      by_cases same : blockAt Z x = blockAt Z y
      · exact (congrArg label same).le
      · exact label_le (bnd x) (bnd y) (inc h hx hy le same)
    · right
      intro x hx y hy le
      by_cases same : blockAt Z x = blockAt Z y
      · exact (congrArg label same).ge
      · exact label_le (bnd y) (bnd x) (dec h hx hy le same)
  · intro x hx
    obtain ⟨u,hu,le⟩ := (bnd x).2.1
    exact le.trans_lt (cap u (Compress.subset sub hx hu))
  · intro z hz x hx y hy
    exact congrArg label ((block_eq apart hz hx).trans (block_eq apart hz hy).symm)
  intro j V
  by_cases wide : ∃ x ∈ V, Interior r (blockAt Z x) j
  · obtain ⟨x,hx,wide⟩ := wide
    refine .inl ⟨blockAt Z x,genuine wide,?_⟩
    intro y hy
    by_cases same : blockAt Z x = blockAt Z y
    · rw [same]; exact inside Z y
    have by' : Bounds r (blockAt Z y) j := hy.2 ▸ bnd y
    apply False.elim (separated wide by' _)
    rcases le_total x y with h|h
    · exact mono.imp (fun m => inc m hx.1 hy.1 h same) (fun m => dec m hx.1 hy.1 h same)
    · exact Or.symm (mono.imp (fun m => inc m hy.1 hx.1 h (Ne.symm same))
        (fun m => dec m hy.1 hx.1 h (Ne.symm same)))
  · have small (x : ℝ) (hx : x ∈ V) : j ≤ r x ∧ r x ≤ j+1 := by
      have bx : Bounds r (blockAt Z x) j := hx.2 ▸ bnd x
      exact (bx.2.2.resolve_right fun bad => wide ⟨x,hx,bad⟩) x (inside Z x)
    right
    rintro ⟨x,hx,hy⟩
    have a := (small x hx).1
    have b := (small _ hy).2
    rw [step _ hx.1 hy.1] at b
    omega

end MISR.Integration.Destination.Native
