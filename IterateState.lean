module
public import IterateNorm
public import GlobalMarked
public import ResFirst
public import ExtraTrBirth
public import Outcomes
@[expose] public section

/-! A state valid for another round. Scalar normalization concerns paths only.
Every pending leg has a finite PL description and lives in the physical record.
The marks are distributed anew from the surviving identifiers. -/
namespace MISR.Integration.Iteration
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Predecessor
open Lax610153.Bands (states)
open Lax610153.Versions (Record)
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Plan MISR.Walk.Priority
open MISR.Walk.Marked MISR.Walk.Overlay.Cyclic
open Destination (Space)
open Destination.Native.Reseal Destination.Native.Render Election
open scoped Classical
variable {B : Cell} {A : Source B} {k : ℕ} {r : Record A (m k) (s k)} {ι : Type}

structure State (r : Record A (m k) (s k)) (ι : Type) where
  n : ℕ
  mate : Tick → Option Tick
  L : ℕ → Space n mate
  J : Type
  F : Family J ℝ (m k) L
  X : Sample F ι
  signs : ∃ σ : PortSigns (Set Cell), RealPL.Coherent r σ
  prior : ∀ x y, mate x = some y → r.P x y
  cover : ∀ v : Fin (m k), ∀ x : Tick, (L v.val).covered x.1 ↔ x ∈ states r
  sound : ∀ v : Fin (m k), Sound (L v.val) r
  first : ∀ v : Fin (m k), ∀ j, ((L v.val).rows j).cyclic = false →
    ∀ x, ((L v.val).rows j).dom x → ((L v.val).rows j).level 0 x = x
  full : ∀ a, (F.pending a).FullLegs
  fresh : ∀ a x, (F.pending a).pair.dom x →
    r.P ((F.pending a).pair.tip false x) ((F.pending a).pair.tip true x)
  pl : ∀ a w, PLOn (F.pending a).pair.dom ((F.pending a).pair.level w)
  lim : Limit (m k) L
  hist : Staggered (Set Cell) ℝ (m k) (oldOffers L)

namespace State
variable (Y : State r ι)

noncomputable def pair (i : ι) : Tick × Tick :=
  (Y.X.physical i false, Y.X.physical i true)

noncomputable def lists : ℕ := Round.total (m k) Y.L

abbrev Spec := Label Y.J (m k) Y.n

end State

variable {n : ℕ} {mate : Tick → Option Tick} {L : ℕ → Space n mate} {J : Type}

structure PendingFrame (r : Record A (m k) (s k)) (J : Type) (L : ℕ → Space n mate) where
  ids : List J
  all : ∀ a, a ∈ ids
  pending : J → Pending ℝ (m k) L
  matching : ∀ a b x y t u, (pending a).pair.dom t → (pending b).pair.dom u →
    (pending a).pair.tip x t = (pending b).pair.tip y u → a = b ∧ x = y
  signs : ∃ σ : PortSigns (Set Cell), RealPL.Coherent r σ
  prior : ∀ x y, mate x = some y → r.P x y
  cover : ∀ v : Fin (m k), ∀ x : Tick, (L v.val).covered x.1 ↔ x ∈ states r
  sound : ∀ v : Fin (m k), Sound (L v.val) r
  first : ∀ v : Fin (m k), ∀ j, ((L v.val).rows j).cyclic = false →
    ∀ x, ((L v.val).rows j).dom x → ((L v.val).rows j).level 0 x = x
  full : ∀ a, (pending a).FullLegs
  fresh : ∀ a x, (pending a).pair.dom x →
    r.P ((pending a).pair.tip false x) ((pending a).pair.tip true x)
  pl : ∀ a w, PLOn (pending a).pair.dom ((pending a).pair.level w)
  lim : Limit (m k) L
  hist : Staggered (Set Cell) ℝ (m k) (oldOffers L)

namespace PendingFrame
variable (G : PendingFrame r J L)

include G in
theorem bounded (v : Fin (m k)) (j : Fin n) (plain : ((L v.val).rows j).cyclic = false) :
    Marked.Bounded ((L v.val).rows j).dom := by
  let U := (L v.val).rows j
  refine ⟨r.R.lo (U.panel 0),r.R.hi (U.panel 0),?_⟩
  intro x hx
  have here := (G.cover v (U.entry x 0)).mp ⟨j,0,x,Nat.zero_le _,hx,rfl⟩
  have b : U.level 0 x ∈ Set.Icc (r.R.lo (U.panel 0)) (r.R.hi (U.panel 0)) := here.2
  rw [show U.level 0 x = x from G.first v j plain x hx] at b
  exact b

include G in
theorem rows (v : Fin (m k)) (j : Fin n) (plain : ((L v.val).rows j).cyclic = false)
    (i : ℕ) (hi : i ≤ ((L v.val).rows j).d) :
    PLOn ((L v.val).rows j).dom (((L v.val).rows j).level i) := by
  apply RealPL.row_pl G.prior (L v.val) j _ hi
  exact (PLOn.translate ((L v.val).rows j).convex 0).congr
    (fun x hx => (add_zero x).trans (G.first v j plain x hx).symm)

theorem charts (a : J) (q : Signature (m k) n) (v : Fin (m k))
    (ret : (G.pending a).InternalAt q v) :
    Nonempty (Charts (G.pending a) q v) := by
  obtain ⟨σ,co⟩ := G.signs
  obtain ⟨_,_,_,_,_,_,_,_,_,hx,_⟩ := show (G.pending a).InternalAt q v from ret
  exact ⟨ret,G.full a,G.bounded v _ (hx.2 v false).1,σ,
    RealPL.signed_rows co G.prior (L v.val) _,
    RealPL.signed_pair co (G.fresh a),G.pl a,
    fun w => G.rows v _ (hx.2 v w).1 _ (((L v.val).rows (q v w).1).last_le _)⟩

structure Loc (G : PendingFrame r J L) where
  key : Label J (m k) n
  x : {t // (G.pending key.1).cell key.2 t}

noncomputable def atKey (a : Label J (m k) n) (i : G.Loc) :
    Option {x // (G.pending a.1).cell a.2 x} :=
  if e : a = i.key then some ⟨i.x.val,by rw [e]; exact i.x.property⟩ else none

variable [Fintype ι] (z : ι → G.Loc)

noncomputable def marks (a : Label J (m k) n) :=
  Finset.univ.toList.filterMap fun i => G.atKey a (z i)

theorem hit_mem (i : ι) : (z i).x ∈ G.marks z (z i).key := by
  rw [marks,List.mem_filterMap]
  exact ⟨i,by simp,by rw [atKey,dif_pos rfl]⟩

noncomputable def family : Family J ℝ (m k) L where
  ids := G.ids
  all := G.all
  pending := G.pending
  matching := G.matching
  treatment := fun a =>
    if ret : (G.pending a.1).Internal a.2 then
      .returning ret.choose (G.charts a.1 a.2 ret.choose ret.choose_spec).some (G.marks z a)
    else .plain ret

theorem actual (i : ι) :
    ((G.family z).treatment (z i).key).actual (z i).x := by
  by_cases ret : (G.pending (z i).key.1).Internal (z i).key.2
  · simp only [family,dif_pos ret,Treatment.actual]; exact G.hit_mem z i
  · simp [family,ret,Treatment.actual]

noncomputable def start : State r ι where
  n := n
  L := L
  mate := mate
  J := J
  F := G.family z
  X := ⟨fun i => (z i).key,fun i => (z i).x,G.actual z⟩
  signs := G.signs
  prior := G.prior
  cover := G.cover
  sound := G.sound
  first := G.first
  full := G.full
  fresh := G.fresh
  pl := G.pl
  lim := G.lim
  hist := G.hist

end PendingFrame
end MISR.Integration.Iteration
