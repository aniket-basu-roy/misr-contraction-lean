module
public import EndOpenCost
public import RenderCycles
public import Lax610153Proofs.StripDomain
@[expose] public section

/-! Opening the clipped ends of a new cyclic slot. All claims concern
the original physical points, including auxiliary fibers. A walk in a
union of disjoint open pieces lifts through one piece. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Orientation
open Lax610153.Bands Lax610153.Paths Lax610153.BandMaps
open Lax610153.CyclicStrip Lax610153.Predecessor Lax610153Proofs
open Lax610153.Versions (Record)
open MISR.Walk MISR.Walk.Overlay MISR.Integration.RealPL
open scoped Classical

variable {B : Cell} {A : Source B} {m s n : ℕ}
    {mate : Tick → Option Tick} {L : Space n mate} {r : Record A m s}

theorem path_cost (common : Common L r) :
    domainCost (path L) (2 * (units L false).ncard) := by
  obtain ⟨U,til,cost,_⟩ := tiling common
  have stays (x y : Tick) (h : path L x y) : x ∈ pathDomain L := by
    obtain ⟨j,plain,t,ht,k,hk,⟨rfl,_⟩|⟨rfl,_⟩⟩ := h
    · exact ⟨⟨j,k,t,hk.le,ht,rfl⟩,only (j:=j) (i:=k) (t:=t) ⟨hk.le,ht,rfl⟩ plain⟩
    · exact ⟨⟨j,k+1,t,hk,ht,rfl⟩,only (j:=j) (i:=k+1) (t:=t) ⟨hk,ht,rfl⟩ plain⟩
  obtain ⟨F,fin,price,bands,covers⟩ :=
    strip_domain (paired common) til stays (fun _ h => h)
  exact ⟨F,fin,price.trans (Nat.mul_le_mul_left 2 cost),bands,covers⟩

theorem path_lift (L : Space n mate) :
    ∀ w : Word Tick, Switches flip w → (∀ e ∈ w, path L e.1 e.2) → L.offer w :=
  fun _ sw each => L.read_offer sw (fun e he => path_read (each e he))

/-- A nonempty switching walk must stay on the support carrying its
first edge. Covers need neither a canonical index nor a nonempty index type. -/
theorem join_lift {ι : Type} {P : Lax610153.Walks.System}
    (R : ι → Lax610153.Walks.System)
    (cover : ∀ x y, P x y → ∃ j, R j x y)
    (single : ∀ j k x y z w, R j x y → R k z w → flip y = z → j = k)
    (lift : ∀ j, ∀ w : Word Tick, Switches flip w →
      (∀ e ∈ w, R j e.1 e.2) → L.offer w) :
    ∀ w : Word Tick, Switches flip w → (∀ e ∈ w, P e.1 e.2) → L.offer w := by
  have unique (w : Word Tick) (e : Tick × Tick) (j : ι)
      (sw : Switches flip (e::w)) (all : ∀ f ∈ e::w, P f.1 f.2)
      (start : R j e.1 e.2) : ∀ f ∈ e::w, R j f.1 f.2 := by
    induction w generalizing e with
    | nil =>
      intro f hf
      rw [List.mem_singleton.mp hf]
      exact start
    | cons g tail ih =>
      obtain ⟨k,hk⟩ := cover _ _ (all g (List.mem_cons_of_mem _ (by simp)))
      have same := single j k _ _ _ _ start hk sw.1
      subst k
      intro f hf
      rcases List.mem_cons.mp hf with rfl|rest
      · exact start
      · exact ih g sw.2 (fun u hu => all u (List.mem_cons_of_mem _ hu)) hk f rest
  rintro (_|⟨e,w⟩) sw all
  · exact .inl rfl
  obtain ⟨j,hj⟩ := cover _ _ (all e (by simp))
  exact lift j _ sw (unique w e j sw all hj)

/-- The restrictions inherit pairing and a path length bound from the
physical walk invariant. Singleton soundness is only needed to identify
the oriented pairs with the upstream record. -/
theorem lift_path_system {P : Lax610153.Walks.System}
    {L : ℕ → Space n mate} {v : Fin m}
    (sound : Sound (L v.val) r) (history : Staggered (Set Cell) ℝ m (oldOffers L))
    (rev : ∀ x y, P x y → P y x)
    (lift : ∀ w : Word Tick, Switches flip w → (∀ e ∈ w, P e.1 e.2) → (L v.val).offer w) :
    Paired P ∧ (∀ x y, P x y → r.P x y) ∧ short P (2^m) := by
  have sub (x y : Tick) (edge : P x y) : r.P x y := by
    apply sound x y
    apply lift [(x,y)] trivial
    intro e he
    rw [List.mem_singleton.mp he]
    exact edge
  refine ⟨⟨rev,⟨fun _ _ _ a b => r.pairs.matching.1 _ _ _ (sub _ _ a) (sub _ _ b),
    fun _ _ _ a b => r.pairs.matching.2 _ _ _ (sub _ _ a) (sub _ _ b)⟩,
    fun _ h => r.pairs.different _ (sub _ _ h)⟩,sub,?_⟩
  intro d t ht
  let p := fun a => other (t a)
  let M := matchOf (lookup r.P)
  let V : MISR.Walk.Versions m :=
    ⟨1,fun _ => v.val,by intro i j hi hj _; omega,fun _ _ => v.isLt⟩
  have step (i : ℕ) (hi : i < d) : P (flip (p i)) (p (i+1)) := by
    rw [show flip (p i) = t i from twice (t i)]
    exact ht i hi
  have sw := switches_of_follows (outward_follows (M:=M) (c:=p) (d:=d)
    flip_flip (fun i hi => ⟨(lookup_iff r.pairs.matching _ _).mpr (sub _ _ (step i hi)),
      (lookup_iff r.pairs.matching _ _).mpr (sub _ _ (rev _ _ (step i hi)))⟩) false)
  have offered : (L v.val).offer (rowWord M p d) := by
    apply lift _ sw
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    exact step i (List.mem_range.mp hi)
  have cap := history.bound V _ (show 0 < 1 by decide) (fun _ _ => offered)
  simp only [V,rowWord,List.length_map,List.length_range] at cap
  exact (Nat.le_succ _).trans (cap.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))

variable {i : ℕ} {C : Cycle s} {u : Fin s} {F : Finset (Set ℝ)}
    {T : Set ℝ → Fin s → Set ℝ} {a : RowChart m i L C}

theorem clipped_reverse (x y : Tick) (e : clipped C F T x y) : clipped C F T y x := by
  obtain ⟨V,hV,j,edge⟩ := e
  exact ⟨V,hV,j,Or.symm edge⟩

theorem clipped_away (rows : LocalRows C)
    (split : CoreFringe C.h C.num s u (time '' C.base) F)
    (fit : ∀ V ∈ F, Border a V (T V)) :
    ∀ x y, clipped C F T x y → occupies C C.base x ∧
      ¬ occupies (center u C) (center u C).base x := by
  rintro x y ⟨V,hV,j,edge⟩
  obtain ⟨b,hb,k,hk,eq⟩ := edge_position edge
  refine ⟨⟨b,hb.1,k,hk,eq⟩,?_⟩
  rintro ⟨d,hd,l,hl,test⟩
  obtain ⟨_,rfl⟩ := rows.unique k hk l hl b hb.1 d hd.1 (eq.trans test.symm)
  have inV : time b ∈ V := (fit V hV).1.1 j hb.2
  exact ((split.cover (time b)).mpr ⟨V,hV,inV⟩).2 hd.2

theorem clipped_lift (rows : LocalRows C)
    (split : CoreFringe C.h C.num s u (time '' C.base) F)
    (fit : ∀ V ∈ F, Border a V (T V)) :
    ∀ w : Word Tick, Switches flip w → (∀ e ∈ w, clipped C F T e.1 e.2) → L.offer w := by
  apply join_lift (fun j : {V // V ∈ F} => kept (C,j.val) (T j.val))
  · rintro x y ⟨V,hV,edge⟩
    exact ⟨⟨V,hV⟩,edge⟩
  · rintro ⟨V,hV⟩ ⟨W,hW⟩ x y z w ⟨j,prev⟩ ⟨k,next⟩ conn
    obtain ⟨b,hb,l,hl,eq⟩ := edge_position (Or.symm prev)
    obtain ⟨d,hd,g,hg,test⟩ := edge_position next
    have same := congrArg Prod.fst conn
    obtain ⟨_,rfl⟩ := rows.unique l hl g hg b hb.1 d hd.1 (eq.trans (same.trans test.symm))
    have first : time b ∈ V := (fit V hV).1.1 j hb.2
    have last : time b ∈ W := (fit W hW).1.1 k hd.2
    exact Subtype.ext ((split.at_point hV first).trans (split.at_point hW last).symm)
  exact fun j => (fit _ j.property).2.2

end MISR.Integration.Destination.Native.Render
