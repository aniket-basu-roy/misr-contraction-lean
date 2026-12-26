module
public import CutExact
@[expose] public section

namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Returns
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic MISR.Walk.Marked

variable {s n m i : ℕ} {mate : Tick → Option Tick} {L : Space n mate}
  {p : Slice s} {a : RowChart m i L p.1}

def Narrow {S : Strip ℝ (Set Cell) ℝ} (D : Book m i S) : Prop :=
  ∀ b, D.system.width b ≤ m

theorem Narrow.owner {S : Strip ℝ (Set Cell) ℝ} {D : Book m i S}
    (small : Narrow D) (pos : 0 < m) (x : Tick) : D.system.owner x < m := by
  unfold Opened.System.owner
  split
  · rename_i h
    obtain ⟨b,_,_,lt,_,_⟩ := h.choose_spec
    exact lt.trans_le (small b)
  · exact pos

theorem born_narrow {J : Type} {mate : Tick → Option Tick}
    {L : ℕ → Space n mate} {B : Plan J ℝ m L} (R : Plan.Round B)
    (a : Plan.Label J m n) {j : Fin m}
    (A : MISR.Walk.Marked.Charts (B.pending a.1) a.2 j)
    (c : MISR.Walk.Marked.Complete ℝ) (ts : List {t // (B.pending a.1).cell a.2 t})
    (res : Fin m) (eq : B.batch a = A.batch c ts res) (k : Fin m)
    (hk : (B.pending a.1).InternalAt a.2 k) :
    Narrow (R.originBook a A c ts res eq k hk) :=
  fun b => A.size c ts res b.val

private theorem index_span (f : ℕ → ℕ) (s : ℕ)
    (succ : ∀ j, j+1 < s → f j+1 = f (j+1) ∨ f (j+1)+1 = f j)
    (dir : (∀ j, j+1 < s → f j ≤ f (j+1)) ∨ (∀ j, j+1 < s → f (j+1) ≤ f j))
    (bound : ∀ j, j < s → f j < m) : s ≤ m := by
  by_cases z : s = 0
  · omega
  have last := bound (s-1) (by omega)
  have first := bound 0 (by omega)
  rcases dir with h|h
  · have rise (j : ℕ) (hj : j < s) : f 0 + j = f j := by
      induction j with
      | zero => omega
      | succ j ih =>
        have prev := ih (by omega)
        have le := h j hj
        have st := succ j hj
        omega
    have := rise (s-1) (by omega)
    omega
  · have fall (j : ℕ) (hj : j < s) : f j + j = f 0 := by
      induction j with
      | zero => omega
      | succ j ih =>
        have prev := ih (by omega)
        have le := h j hj
        have st := succ j hj
        omega
    have := fall (s-1) (by omega)
    omega

theorem Moving.span (mv : Moving p) (reg : Regular p.1)
    (idx : ℝ → ℕ) (bounded : ∀ x ∈ p.2, idx x < m)
    (order : MonotoneOn idx p.2 ∨ AntitoneOn idx p.2)
    (step : ∀ x ∈ p.2, ∀ y ∈ p.2, y = p.1.h x →
      idx x + 1 = idx y ∨ idx y + 1 = idx x) : s ≤ m := by
  obtain ⟨z,_,moves,eq⟩ := mv
  obtain ⟨I,interval,_,cover,next,_⟩ :=
    moving_block_rows reg.numbering p.1.shift moves
  rw [← eq] at cover
  have hs := Nat.zero_lt_of_lt p.1.shift.isLt
  obtain ⟨x,hx⟩ := (interval 0 hs).1
  let t : ℕ → ℝ := Nat.rec x (fun _ u => p.1.h u)
  have inI (j : ℕ) (hj : j < s) : t j ∈ I j := by
    induction j with
    | zero => exact hx
    | succ j ih =>
      rw [← next j hj]
      exact Set.mem_image_of_mem _ (ih (by omega))
  have own (j : ℕ) (hj : j < s) : t j ∈ p.2 := (cover _).mpr ⟨j,hj,inI j hj⟩
  have dir : (∀ j, t j ≤ t (j+1)) ∨ (∀ j, t (j+1) ≤ t j) := by
    rcases le_total x (p.1.h x) with h|h
    · left
      intro j
      induction j with
      | zero => exact h
      | succ j ih => exact p.1.h.monotone ih
    · right
      intro j
      induction j with
      | zero => exact h
      | succ j ih => exact p.1.h.monotone ih
  apply index_span (fun j => idx (t j)) s
    (fun j hj => step _ (own j (by omega)) _ (own (j+1) hj) rfl) _
    (fun j hj => bounded _ (own j hj))
  rcases dir with up|down <;> rcases order with inc|dec
  · exact .inl fun j hj => inc (own j (by omega)) (own _ hj) (up j)
  · exact .inr fun j hj => dec (own j (by omega)) (own _ hj) (up j)
  · exact .inr fun j hj => inc (own _ hj) (own j (by omega)) (down j)
  · exact .inl fun j hj => dec (own _ hj) (own j (by omega)) (down j)

theorem no_origin (mv : Moving p) (reg : Regular p.1) (short : Narrow a.book)
    (lt : m < s) : ¬Nonempty (Origin p a) := by
  rintro ⟨o⟩
  have pos := Nat.zero_lt_of_lt (o.valid.trans_le (a.book.system.family o.b).size_le)
  apply (Nat.not_le.mpr lt)
  apply mv.span reg o.idx _ o.order o.unitStep
  intro t ht
  obtain ⟨z,hz,_,eq⟩ := mv
  obtain ⟨x,hx,rfl⟩ := reg.blocks z hz (eq ▸ ht)
  rw [← (o.pin x ⟨hx,ht⟩).1]
  exact short.owner pos _

end MISR.Integration.Destination.Native
