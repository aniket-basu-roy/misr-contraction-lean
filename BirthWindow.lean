module
public import BirthModel
@[expose] public section

/-! A one-row cycle with a nonempty native grid and a physical jump. -/
namespace MISR.Integration.Destination.Native.Model
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Returns
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

noncomputable section

variable {s m : ℕ}

structure Window (s : ℕ) where
  n : ℝ → ℤ
  num : Numbering unitMap n
  shift : Fin s
  t : ℝ
  a : t ∈ block unitMap n s shift 0
  b : t+1 ∈ block unitMap n s shift 0
  c : t+1+1 ∈ block unitMap n s shift 0

theorem moves : unitMap 0 ≠ 0 := by simp [unitMap]

theorem make (hs : 2 < s) : Nonempty (Window s) := by
  obtain ⟨n,num⟩ := return_numbering unitMap
  let r : Fin s := ⟨0,by omega⟩
  obtain ⟨I,interval,_,cover,next,_⟩ := moving_block_rows num r moves
  obtain ⟨t,ht⟩ := (interval 0 (by omega)).1
  have h1 : t+1 ∈ I 1 := by
    rw [← next 0 (by omega)]
    exact Set.mem_image_of_mem _ ht
  have h2 : t+1+1 ∈ I 2 := by
    rw [← next 1 hs]
    exact Set.mem_image_of_mem _ h1
  exact ⟨⟨n,num,r,t,(cover _).mpr ⟨0,by omega,ht⟩,(cover _).mpr ⟨1,by omega,h1⟩,
    (cover _).mpr ⟨2,hs,h2⟩⟩⟩

namespace Window
variable (w : Window s)

def W := block unitMap w.n s w.shift 0
def C : Cycle s where
  base := {x | x.1.1 = ∅ ∧ x.2 = true ∧ time x ∈ w.W}
  len := 1
  row _ := id
  h := unitMap
  num := w.n
  shift := w.shift

def p : Slice s := (w.C,w.W)
def M : Family s := ⟨fun _ _ => False,{w.C}⟩
def D : Set (Slice s) := {w.p}
def F : Lax610153.Walks.System := fun x y => x = y ∧ time x ≤ w.t+1

theorem image : time '' w.C.base = w.W := by
  ext x
  exact ⟨fun ⟨_,h,e⟩ => e ▸ h.2.2,fun h => ⟨pin true x,⟨rfl,rfl,h⟩,rfl⟩⟩

theorem band : Band w.C.base := by
  refine ⟨⟨pin true w.t,rfl,rfl,w.a⟩,?_,?_⟩
  · intro x hx y hy
    exact ⟨hx.1.trans hy.1.symm,hx.2.1.trans hy.2.1.symm⟩
  · intro x hx y hy z same l r
    exact ⟨same.1.symm.trans hx.1,same.2.symm.trans hx.2.1,
      (block_interval w.num (Nat.zero_lt_of_lt w.shift.isLt) _ 0).out hx.2.2 hy.2.2 ⟨l,r⟩⟩

theorem zeroIn : (0 : ℝ) ∈ time '' w.C.base := by
  rw [w.image]
  exact (block_partition_at w.shift 0).1

theorem regular : Regular w.C := by
  refine ⟨w.band,by exact Nat.zero_lt_succ _,fun _ _ =>
    ⟨w.band.fixed,id,id_clock,fun _ _ => rfl⟩,?_,w.num,?_⟩
  · intro i hi j hj x hx y hy eq
    change i < 1 at hi
    change j < 1 at hj
    exact ⟨by omega,Prod.ext eq (hx.2.1.trans hy.2.1.symm)⟩
  · rw [w.image]
    intro x hx
    exact ((block_partition_at (n:=w.n) (h:=unitMap) w.shift 0).2 x hx).symm.subset

theorem moving : Moving w.p := ⟨0,w.zeroIn,moves,rfl⟩

theorem whole : wholePart w.C w.W := by
  refine ⟨⟨w.t,w.a⟩,block_interval w.num (Nat.zero_lt_of_lt w.shift.isLt) _ 0,
    w.image.symm.subset,?_⟩
  intro x hx
  exact ((block_partition_at (n:=w.n) (h:=unitMap) w.shift 0).2 x hx).symm.subset

theorem opened : w.p ∈ openedSet w.F w.D := by
  refine ⟨rfl,?_⟩
  intro saved
  have lt := (saved.2 0 (by exact Nat.zero_lt_succ _) (pin true (w.t+1+1))
    ⟨⟨rfl,rfl,w.c⟩,w.c⟩).1.2
  exact (not_le.mpr (lt_add_one (w.t+1))) lt

theorem noGap : ¬Gap w.F w.p := by
  rintro ⟨i,_,bad⟩
  exact bad (pin true w.t) ⟨⟨rfl,rfl,w.a⟩,w.a⟩
    ⟨(∅,w.t),true,false,⟨rfl,(lt_add_one w.t).le⟩,rfl,(lt_add_one w.t).le⟩

theorem division : Division w.M.rings w.F w.D := by
  refine ⟨Set.finite_singleton _,?_,?_,?_,?_,?_⟩
  · rintro p (rfl : p = w.p)
    exact Set.mem_singleton _
  · rintro p (rfl : p = w.p)
    exact w.whole
  · intro p hp q hq _ _ _ _
    exact (show p = w.p from hp).trans (show q = w.p from hq).symm
  · intro C hc z hz
    have eq : C = w.C := hc
    subst C
    exact ⟨w.W,Set.mem_singleton _,w.image ▸ hz⟩
  · intro p hp _ n a h
    have eq : p = w.p := hp
    subst p
    apply (moving_strip w.regular w.zeroIn moves n a _).trans (Nat.sub_le _ _)
    intro i hi
    obtain ⟨x,y,hx,hy,edge⟩ := h i hi
    rw [← hx.1,← hy.1]
    exact edge

theorem classified : Classified w.F w.D := by
  intro p hp
  rw [show p = w.p from hp.1]
  exact .inl w.moving

theorem regAll : ∀ C ∈ w.M.rings, Regular C := by
  intro C hc
  rw [show C = w.C from hc]
  exact w.regular

end Window
end
end MISR.Integration.Destination.Native.Model
