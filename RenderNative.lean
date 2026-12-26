module
public import RenderCycles
@[expose] public section

/-! Compile a native cyclic list directly. The input concerns only the
numbered return in first-row time, closure at complete block boundaries,
the native book and its physical turn relation. All row clocks, base
ownership and chart incidence are derived. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Bands Lax610153.Paths Lax610153.Strips Lax610153.ItineraryWindows
open Lax610153.CyclicStrip Lax610153.Predecessor Lax610153Proofs
open Lax610153.Versions (Record)
open MISR.Walk MISR.Walk.Overlay
open scoped Classical

variable {B : Cell} {A : Source B} {m s n : ℕ}
    {mate : Tick → Option Tick} {L : Space n mate} {r : Record A m s}
    {j : Fin n} {t : ℝ} {i : ℕ} {x y : Tick}

open Lax610153.Returns MISR.Walk.Overlay.Cyclic

def starts (S : Physical) := {x : Tick | ∃ t, S.dom t ∧ forward S t 0 = x}
noncomputable def recover (S : Physical) (x : Tick) :=
  Function.invFunOn (S.level 0) {u | S.dom u} (time x)

theorem recover_start {S : Physical} (d : S.dom t) :
    recover S (forward S t 0) = t := by
  have inj : Set.InjOn (S.level 0) {u | S.dom u} :=
    fun u hu v hv => S.inject _ (Nat.zero_le _) u v hu hv
  exact inj.leftInvOn_invFunOn d

theorem start_band {S : Physical} (live : ∃ t, S.dom t) : Band (starts S) := by
  obtain ⟨t,d⟩ := live
  refine ⟨⟨_,t,d,rfl⟩,?_,?_⟩
  · rintro _ ⟨u,_,rfl⟩ _ ⟨v,_,rfl⟩
    exact ⟨rfl,rfl⟩
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ z h l g
    change S.level 0 u ≤ time z at l
    change time z ≤ S.level 0 v at g
    obtain ⟨w,hw,e⟩ := S.image 0 (Nat.zero_le _) ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ l g
    exact ⟨w,hw,Prod.ext (Prod.ext h.1 e) h.2⟩

structure ReturnData (s : ℕ) {S : Physical} (D : Book m i S) where
  h : ℝ ≃o ℝ
  num : ℝ → ℤ
  shift : Fin s
  numbering : Numbering h num
  blocks : ∀ z ∈ time '' starts S, block h num s shift z ⊆ time '' starts S
  turn : ∀ u v, S.dom u → S.dom v → S.level 0 v = h (S.level 0 u) →
    D.turn (forward S u S.d,S.entry v 0)

namespace ReturnData
variable {S : Physical} {D : Book m i S} (d : ReturnData s D)

noncomputable def cycle : Cycle s where
  base := starts S
  len := S.d + 1
  row := fun k x => forward S (recover S x) k
  h := d.h
  num := d.num
  shift := d.shift

theorem at_start (q : S.dom t) (k : ℕ) :
    d.cycle.row k (forward S t 0) = forward S t k := by
  change forward S (recover S (forward S t 0)) k = _
  rw [recover_start q]

theorem maps {j : Fin n} {D : Book m i (L.rows j)} (a : ReturnData s D)
    (common : Common L r) (live : ∃ t, (L.rows j).dom t)
    (k : ℕ) (hk : k < a.cycle.len) : LocalMap a.cycle.base (a.cycle.row k) := by
  change k < (L.rows j).d + 1 at hk
  have go (t) (ht : (L.rows j).dom t) : follows r.P k (forward (L.rows j) t) := by
    intro p hp
    apply common
    rw [forward,forward,twice]
    exact (L.links _ _ ht p (hp.trans_le (Nat.le_of_lt_succ hk))).1
  obtain ⟨t,ht⟩ := live
  obtain ⟨f,hf,read⟩ := itinerary_clock r k _ (go t ht)
  constructor
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [a.at_start hu,a.at_start hv]
    exact ⟨rfl,rfl⟩
  · refine ⟨f,hf,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    rw [a.at_start hu]
    exact (read _ (go u hu) (fun _ _ => ⟨rfl,rfl⟩)).symm

theorem regular {j : Fin n} {D : Book m i (L.rows j)} (a : ReturnData s D)
    (common : Common L r) (live : ∃ t, (L.rows j).dom t) : Regular a.cycle := by
  refine ⟨start_band live,Nat.zero_lt_succ _,a.maps common live,?_,a.numbering,a.blocks⟩
  rintro l hl k hk _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ eq
  rw [a.at_start hu,a.at_start hv] at eq
  have key := L.row_unique (s:=j) (i:=l) (u:=u) (t:=j) (k:=k) (w:=v)
    ⟨Nat.le_of_lt_succ hl,hu,rfl⟩ ⟨Nat.le_of_lt_succ hk,hv,eq.symm⟩
  exact ⟨key.2.1,congrArg (fun b => forward (L.rows j) b 0) key.2.2⟩

noncomputable def chart {j : Fin n} {D : Book m i (L.rows j)} (a : ReturnData s D)
    (stored : D.Native L j) : RowChart m i L a.cycle where
  slot := j
  book := D
  stored := stored
  coord := recover (L.rows j)
  len := rfl
  live := by
    rintro _ ⟨t,ht,rfl⟩
    rwa [recover_start ht]
  row := by
    rintro _ ⟨t,ht,rfl⟩ k _
    rw [recover_start ht,a.at_start ht,forward,twice]
  turn := by
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ eq
    rw [a.at_start hu,a.at_start hv,show other (forward (L.rows j) v 0) = (L.rows j).entry v 0 from twice _]
    exact a.turn u v hu hv eq

theorem touch {j : Fin n} {D : Book m i (L.rows j)} (a : ReturnData s D) (x : Tick) :
    L.touches j x ↔ occupies a.cycle a.cycle.base x := by
  constructor
  · rintro ⟨k,t,hk,ht,eq⟩
    refine ⟨_,⟨t,ht,rfl⟩,k,Nat.lt_succ_of_le hk,?_⟩
    rw [a.at_start ht]
    exact eq
  · rintro ⟨_,⟨t,ht,rfl⟩,k,hk,eq⟩
    rw [a.at_start ht] at eq
    exact ⟨k,t,Nat.le_of_lt_succ hk,ht,eq⟩

end ReturnData
abbrev asLive (a : Loop L) : Live L := ⟨a.val,a.property.2,a.property.1⟩

/-- A chart is built directly from each live slot, with no separate Lax
cycle or correspondence table supplied. -/
noncomputable def ofCatalog {G : ℕ → Space n mate} (cat : Catalog m G) (v : Fin m)
    (common : Common (G v.val) r)
    (data : ∀ a : Loop (G v.val), ReturnData s (cat.book v (asLive a)))
    (mount : ∀ a : Loop (G v.val), Mount (cat.book v (asLive a))) :
    Layout (G v.val) m v.val s where
  ring := fun j => (data j).cycle
  chart := fun j => Reseal.Chart.initial ((data j).chart (cat.stored v (asLive j)))
    (mount j) ((data j).regular common j.property.1)
  available := fun _ => Reseal.Chart.initialAvailable _ _ _
  height := fun _ => rfl
  touch := fun j => (data j).touch

end MISR.Integration.Destination.Native.Render
