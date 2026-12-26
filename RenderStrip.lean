module
public import RenderPath
@[expose] public section

/-! One live path slot gives exactly one strip, even with a reversed
spelling or a singleton domain. The time clocks come from the shared
record along that spelling. -/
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

variable {b : Bool} {S : Physical}

noncomputable def display (L : Space n mate) (j : Fin n) (b : Bool) : Up where
  start := {z | ∃ t, (L.rows j).dom t ∧ readList (L.rows j) b t 0 = z}
  len := (L.rows j).d
  route := route (path L)

theorem at_index (common : Common L r) (d : (L.rows j).dom t)
    (p : (L.rows j).cyclic = false) (hi : i ≤ (L.rows j).d) :
    (display L j b).route (readList (L.rows j) b t 0) i = readList (L.rows j) b t i :=
  route_at (paired common) (read_complete common d p b).1 _ hi

theorem located (common : Common L r) (p : (L.rows j).cyclic = false)
    (hi : i ≤ (L.rows j).d) :
    lies (display L j b) i x ↔ (L.rows j).onRow (index (L.rows j) b i) x.1 := by
  constructor
  · rintro ⟨_,⟨t,d,rfl⟩,eq⟩
    rw [at_index common d p hi,read_vertex] at eq
    exact ⟨t,d,eq⟩
  · rintro ⟨t,d,eq⟩
    refine ⟨_,⟨t,d,rfl⟩,?_⟩
    rwa [at_index common d p hi,read_vertex]

theorem row_iff (common : Common L r) (p : (L.rows j).cyclic = false)
    (hi : i ≤ (L.rows j).d) :
    x ∈ row (display L j b) i ↔ ∃ t, (L.rows j).dom t ∧ readList (L.rows j) b t i = x := by
  constructor
  · rintro ⟨_,⟨t,d,rfl⟩,eq⟩
    exact ⟨t,d,(at_index common d p hi).symm.trans eq⟩
  · rintro ⟨t,d,rfl⟩
    exact ⟨_,⟨t,d,rfl⟩,at_index common d p hi⟩

theorem read_time (S : Physical) (b : Bool) (t : ℝ) (i : ℕ) :
    time (readList S b t i) = S.level (index S b i) t := congrArg Prod.snd (read_vertex S b t i)

theorem row_band (common : Common L r) (p : (L.rows j).cyclic = false)
    (live : ∃ t, (L.rows j).dom t) (hi : i ≤ (L.rows j).d) :
    Band (row (display L j b) i) := by
  obtain ⟨t,d⟩ := live
  have h := fun x => row_iff (x:=x) (b:=b) common p hi
  refine ⟨⟨_,(h _).mpr ⟨t,d,rfl⟩⟩,?_,?_⟩
  · intro x hx y hy
    obtain ⟨u,_,rfl⟩ := (h _).mp hx
    obtain ⟨v,_,rfl⟩ := (h _).mp hy
    exact read_copy _ _ _ _ _
  · intro x hx y hy z same l g
    obtain ⟨u,hu,rfl⟩ := (h _).mp hx
    obtain ⟨v,hv,rfl⟩ := (h _).mp hy
    rw [read_time] at l g
    obtain ⟨w,hw,e⟩ := (L.rows j).image _ (index_le b hi) ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ l g
    have eq := read_copy (L.rows j) b w u i
    exact (h _).mpr ⟨w,hw,Prod.ext
      (Prod.ext (eq.1.trans same.1) ((read_time _ _ _ _).trans e)) (eq.2.trans same.2)⟩

theorem valid (common : Common L r) (p : (L.rows j).cyclic = false)
    (live : ∃ t, (L.rows j).dom t)
    (choice : ∀ t, (L.rows j).dom t → chosen (L.rows j).d (readList (L.rows j) b t)) :
    Lax610153.Strips.Path (path L) (display L j b) := by
  refine ⟨fun _ _ => rfl,?_,?_,fun _ hi => row_band common p live hi,?_⟩
  · rintro _ ⟨t,d,rfl⟩
    have c := read_complete common d p b
    refine ⟨?_,c.2.1,?_⟩
    · intro i hi
      change i < (L.rows j).d at hi
      rw [at_index common d p hi.le,at_index common d p hi]
      exact c.1 _ hi
    · rw [show (display L j b).len = (L.rows j).d from rfl,at_index common d p (le_refl _)]
      exact c.2.2
  · rintro _ ⟨t,d,rfl⟩
    refine (chosen_congr (a:=readList (L.rows j) b t) ?_).mp (choice t d)
    intro i hi
    rw [at_index common d p hi]
    exact ⟨rfl,rfl⟩
  · intro i hi
    change i ≤ (L.rows j).d at hi
    have trace (u) (hu : (L.rows j).dom u) : follows r.P i (readList (L.rows j) b u) :=
      fun a ha => path_sub common ((read_complete common hu p b).1 _ (ha.trans_le hi))
    obtain ⟨t,d⟩ := live
    obtain ⟨f,clock,eq⟩ := itinerary_clock r i _ (trace t d)
    refine ⟨f,clock,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    rw [at_index common hu p hi]
    exact (eq _ (trace u hu) (fun _ _ => read_copy _ _ _ _ _)).symm

end MISR.Integration.Destination.Native.Render
