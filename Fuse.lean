module
public import SewArrival
public import EndOpen
public import GlobalFixed
@[expose] public section

/-! Assemble a path tiling and the retained centers at the common panel
matching. The new layer stores the original full permissions on every
center. Count nonempty lists, irrespective of the number of padding slots. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.Predecessor Lax610153.CyclicStrip Lax610153Proofs
open Lax610153.Versions (Record)
open Lax610153.StripFamily (Rings onRing)
open Lax610153.Strips (Tiling)
open MISR.Walk MISR.Walk.Overlay
open scoped Classical

open Lax610153.BandMaps (domainCost)
variable {B : Cell} {A : Source B} {n p m i s : ℕ} {mate next : Tick → Option Tick}
    {L : Space n mate} {Y : Space p next} {r : Record A m s}
    {x y : Tick} {e : Tick × Tick} {j : Loop L} {l : Loop Y}

structure Fragment (L : Space n mate) (j : Loop L) (m i s : ℕ) where
  C : Cycle s
  length : (L.rows j.val).d + 1 = C.len
  inside : ∀ x, occupies C C.base x → L.touches j.val x
  chart : C.base.Nonempty → Reseal.Chart m i C
  available : ∀ h, (chart h).Available L
  P : Lax610153.Walks.System
  touch : ∀ x y, P x y → L.touches j.val x
  apart : ∀ x y, P x y → ¬ occupies C C.base x
  reverse : ∀ x y, P x y → P y x
  cost : arrivalCost P (2 * (s * (2 * C.len)))
  lift : ∀ w, Switches flip w → (∀ a ∈ w, P a.1 a.2) → L.offer w

def Fragment.good (f : Fragment L j m i s) (e : Tick × Tick) :=
  f.P e.1 e.2 ∨ ∃ h, guard f.C e.1 e.2 ∧
    ((f.chart h).flag e = false ∨ (f.chart h).retain e)

abbrev Pieces (L : Space n mate) (m i s : ℕ) := ∀ j : Loop L, Fragment L j m i s

def Kept (L : Space n mate) (f : Pieces L m i s) (e : Tick × Tick) :=
  path L e.1 e.2 ∨ ∃ j, (f j).good e

theorem touch_unique {a b : Loop L} (u : L.touches a.val x) (v : L.touches b.val x) :
    a = b := by
  obtain ⟨_,_,hx⟩ := u
  obtain ⟨_,_,hy⟩ := v
  exact Subtype.ext (L.row_unique hx hy).1

theorem path_off_loop (p : L.pathOnly x.1) (h : L.touches j.val x) : False := by
  obtain ⟨i,t,g⟩ := h
  exact Bool.false_ne_true ((p j.val i t g).symm.trans j.property.2)

theorem Fragment.here (f : Fragment L j m i s) (h : f.good e) : L.touches j.val e.1 := by
  rcases h with p | ⟨_,⟨_,_,g⟩,_⟩
  · exact f.touch _ _ p
  obtain ⟨x,hx,a,ha,q⟩ := edge_position g
  exact f.inside _ ⟨_,hx.1,a,ha,q⟩

/-- Offers supported by a copied loop continue in the new layer. -/
theorem offer_copy (copy : Y.rows l.val = L.rows j.val)
    (table : Y.cyclicWords l.val = L.cyclicWords j.val)
    {w : Word Tick} (ok : L.offer w)
    (here : ∀ a ∈ w, L.touches j.val a.1) : Y.offer w := by
  cases w with
  | nil => exact .inl rfl
  | cons a w =>
    have h := here a List.mem_cons_self
    rcases ok with no | path | ⟨b,_,word,supp⟩
    · cases no
    · exact (path_off_loop (j:=j) (((L.path_read path).2 a List.mem_cons_self).2.1) h).elim
    have eq : j.val = b := by
      obtain ⟨_,_,h₁⟩ := h
      obtain ⟨_,_,h₂⟩ := (supp a List.mem_cons_self).1
      exact (L.row_unique h₁ h₂).1
    subst b
    refine .inr (.inr ⟨l.val,l.property.2,by rw [table]; exact word,?_⟩)
    intro e he
    simpa only [Layer.touches,Layer.rowAt,copy] using supp e he

def Fragment.copy (f : Fragment L j m i s) (rows : Y.rows l.val = L.rows j.val)
    (table : Y.cyclicWords l.val = L.cyclicWords j.val) : Fragment Y l m i s where
  C := f.C
  length := by rw [rows,f.length]
  inside := fun x h => by simpa only [Layer.touches,Layer.rowAt,rows] using f.inside x h
  chart := f.chart
  available h w seen := by
    apply offer_copy rows table (f.available h w seen)
    intro e he
    exact f.inside _ (edge_position (seen.1.2 e he))
  P := f.P
  touch := fun x y h => by simpa only [Layer.touches,Layer.rowAt,rows] using f.touch x y h
  apart := f.apart
  reverse := f.reverse
  cost := f.cost
  lift w sw all := offer_copy rows table (f.lift w sw all) (fun e he => f.touch _ _ (all e he))

end MISR.Integration.Destination.Native.Render
