module
public import StaggerTests

/-! # Inherited boundary numbers on transferred physical links

Invert a used target copy once, independent of the witnessing version.
Any carried factor keeps both its original sequence of boundary labels
and its original cell indices in traversal order. No surviving witnesses
are re-enumerated when other versions cease to offer the factor.
-/
@[expose] public section
namespace MISR.Walk.Opened
open Phase

variable {X C K : Type} [LT X] {m : Nat} {A : Offers C} {M : Matching C}
    {F F' : Classifier C} {S : System X C K m A M F}
    {T : C → Option C} {u w : Word C}

namespace System
variable (S : System X C K m A M F)

/-- Values away from the transferred copies play no role. -/
noncomputable def postOwner (T : C → Option C) (y : C) : Nat := by
  classical
  exact if h : ∃ x, T x = some y then S.owner h.choose else 0

noncomputable def postLabel (T : C → Option C) (e : C × C) : Nat :=
  max (S.postOwner T e.1) (S.postOwner T e.2)

theorem post_owner (ht : PartialInjection T) {x y : C} (h : T x = some y) :
    S.postOwner T y = S.owner x := by
  have p : ∃ z, T z = some y := ⟨x,h⟩
  rw [postOwner,dite_eq_left p,ht _ _ _ p.choose_spec h]

theorem post_endpoint (ht : PartialInjection T) {b : K} {i : Nat}
    (inside : i < S.width b) (r : Bool) {y : C}
    (h : T (S.pin b r ((S.grid b).z i)) = some y) : S.postOwner T y = i :=
  (S.post_owner ht h).trans (S.owner_pin r inside ((S.grid b).endpoint i))

theorem post_label (ht : PartialInjection T) {e f : C × C}
    (a : T e.1 = some f.1) (b : T e.2 = some f.2) :
    S.postLabel T f = S.label e := by
  rw [postLabel,S.post_owner ht a,S.post_owner ht b]
  rfl

theorem post_labels (ht : PartialInjection T) (hc : Carries T u w) :
    u.map S.label = w.map (S.postLabel T) := by
  induction u generalizing w with
  | nil => cases w <;> simp [Carries] at *
  | cons a u ih =>
    cases w with
    | nil => contradiction
    | cons b w =>
      simp only [Carries] at hc
      rw [List.map_cons,List.map_cons,S.post_label ht (e:=a) (f:=b) hc.1 hc.2.1,ih hc.2.2]

theorem post_flagged (ht : PartialInjection T) (hc : Carries T u w)
    (hf : FlagTransport T F F') :
    (u.filter F).map S.label = (w.filter F').map (S.postLabel T) := by
  induction u generalizing w with
  | nil => cases w <;> simp [Carries] at *
  | cons a u ih =>
    cases w with
    | nil => contradiction
    | cons b w =>
      simp only [Carries] at hc
      have same : F a = F' b := hf _ _ _ _ hc.1 hc.2.1
      rw [List.filter_cons,List.filter_cons,same]
      split
      · rw [List.map_cons,List.map_cons,S.post_label ht (e:=a) (f:=b) hc.1 hc.2.1,ih hc.2.2]
      · exact ih hc.2.2

theorem post_trace (ht : PartialInjection T) (hc : Carries T u w)
    (hf : FlagTransport T F F') {c : Nat → Nat} (tr : BoundaryTrace F u S.label c) :
    BoundaryTrace F' w (S.postLabel T) c := by
  refine ⟨by rw [← hc.hits_eq hf]; exact tr.moves,?_⟩
  intro i hi
  have cross := List.getElem_of_eq (S.post_flagged ht hc hf).symm
    (show i < ((w.filter F').map (S.postLabel T)).length by simpa using hi)
  rw [List.getElem_map,List.getElem_map] at cross
  rw [cross]
  exact tr.read _ _

end System
namespace Run
variable (Q : Run S)

/-- At a shared endpoint even separately surviving jumps have their old
numbers. This lemma assumes no permission to concatenate the two jumps. -/
theorem transferred_endpoint (ht : PartialInjection T) (two : Q.n = 2) {j : Nat}
    (atZ : Q.point 1 = (S.grid Q.b).z j) {e f : C × C}
    (a : T (Q.jump 0).1 = some e.1) (b : T (Q.jump 0).2 = some e.2)
    (c : T (Q.jump 1).1 = some f.1) (d : T (Q.jump 1).2 = some f.2) :
    S.postLabel T e = (if Q.rev then j+1 else j) ∧
      S.postLabel T f = (if Q.rev then j else j+1) := by
  rw [S.post_label ht (e:=Q.jump 0) (f:=e) a b,S.post_label ht (e:=Q.jump 1) (f:=f) c d]
  exact (Q.boundary_pair two atZ).2.2.2

/-- The original and transferred words have the same consecutive trace
with precisely the same physical start index, also in reverse. -/
theorem transferred_trace (ht : PartialInjection T) (hc : Carries T u w)
    (hf : FlagTransport T F F') (sub : Q.contains u) (multi : 2 ≤ hits F u) :
    ∃ i, i + hits F' w ≤ Q.n ∧
      BoundaryTrace F' w (S.postLabel T) (fun j => Q.cell (i+j)) := by
  obtain ⟨i,lim,read,_⟩ := Q.extract sub multi
  exact ⟨i,by rw [← hc.hits_eq hf]; exact lim,S.post_trace ht hc hf (Q.trace lim read)⟩

/-- Any old witness must avoid its assigned cut on every carried hit.
It may use another embedding of the same word in the original system. -/
theorem transferred_witness (ht : PartialInjection T) (hc : Carries T u w)
    (hf : FlagTransport T F F') (sub : Q.contains u) (multi : 2 ≤ hits F u)
    (k : Nat) (hk : k < (S.family Q.b).size) (offer : S.offers ((S.family Q.b).atIdx k) u) :
    ∀ e ∈ w, F' e = true → S.postLabel T e % (S.family Q.b).size ≠ k := by
  obtain ⟨a,b,inside,avoid⟩ := Q.permission S.covers_self sub multi k hk offer
  intro e he flag
  have mem : S.postLabel T e ∈ (u.filter F).map S.label := by
    rw [S.post_flagged ht hc hf]
    exact List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,flag⟩,rfl⟩
  obtain ⟨f,hf',eq⟩ := List.mem_map.mp mem
  obtain ⟨occ,test⟩ := List.mem_filter.mp hf'
  rw [← eq]
  exact avoid _ (inside _ occ test).1 (inside _ occ test).2

theorem transferred_avoid (ht : PartialInjection T) (hc : Carries T u w)
    (hf : FlagTransport T F F') (sub : Q.contains u) (multi : 2 ≤ hits F u)
    (k : Nat) (hk : k < (S.family Q.b).size) (perm : Q.permits ((S.family Q.b).atIdx k)) :
    ∀ e ∈ w, F' e = true → S.postLabel T e % (S.family Q.b).size ≠ k :=
  Q.transferred_witness ht hc hf sub multi k hk ⟨Q,perm,sub⟩

/-- A single trace and modulus work at once for all old witnesses.
Every actual target witness identified with one of those old witnesses
inherits this cutoff interval without reassigning residues. -/
theorem transferred_numbering (ht : PartialInjection T) (hc : Carries T u w)
    (hf : FlagTransport T F F') (sub : Q.contains u) (multi : 2 ≤ hits F u) :
    ∃ i, i + hits F' w ≤ Q.n ∧
      BoundaryTrace F u S.label (fun j => Q.cell (i+j)) ∧
      BoundaryTrace F' w (S.postLabel T) (fun j => Q.cell (i+j)) ∧
      let lo := min (Q.cell i) (Q.cell (i+hits F' w)) + 1
      ∀ k, k < (S.family Q.b).size → S.offers ((S.family Q.b).atIdx k) u →
        ∀ b, lo ≤ b → b < lo + hits F' w → b % (S.family Q.b).size ≠ k := by
  obtain ⟨i,lim,read,_⟩ := Q.extract sub multi
  have tr := Q.trace lim read
  have carried := S.post_trace ht hc hf tr
  refine ⟨i,by rw [← hc.hits_eq hf]; exact lim,tr,carried,?_⟩
  have h := carried.avoid (P:=S.family Q.b) (B:=fun j _ => S.offers j u)
    (Q.transferred_witness ht hc hf sub multi)
  simpa only [low,Nat.add_zero] using h

end Run
end MISR.Walk.Opened

