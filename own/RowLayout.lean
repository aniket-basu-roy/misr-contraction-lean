module
public import Intervals
public import RowWord

/-!
# Old strips before the overlay

A vertex is a panel and a level. The Boolean selects one of its two
physical copies. Different versions may use different orientations.
Empty domains allow a common finite bound on the strip indices.
-/
@[expose] public section
namespace MISR.Walk.Overlay
abbrev Copy (P Y : Type) := (P × Y) × Bool
abbrev Slot (N : Nat) := Fin N × Bool

def flip {P Y : Type} (a : Copy P Y) : Copy P Y := (a.1,!a.2)
def matchOf {P Y : Type} (mate : Copy P Y → Option (Copy P Y)) : Matching (Copy P Y) :=
  ⟨flip,mate⟩

theorem flip_flip {P Y : Type} (a : Copy P Y) : flip (flip a) = a := by simp [flip]

structure Strip (U P Y : Type) [LE U] [LE Y] where
  dom : U → Prop
  convex : ConvexI dom
  d : Nat
  panel : Nat → P
  level : Nat → U → Y
  port : Nat → Bool
  oriented : ∀ i, i ≤ d → Oriented dom (level i)
  inject : ∀ i, i ≤ d → ∀ x y, dom x → dom y → level i x = level i y → x = y
  image : ∀ i, i ≤ d → ConvexI (fun y => ∃ x, dom x ∧ level i x = y)
  cyclic : Bool

variable {U P Y : Type} [LE U] [LE Y] {N : Nat}
  {mate : Copy P Y → Option (Copy P Y)}

namespace Strip
variable (s : Strip U P Y)
def entry (u : U) (i : Nat) : Copy P Y := ((s.panel i,s.level i u),s.port i)
def lastRow (r : Bool) := if r then s.d else 0
def side (r : Bool) := if r then !s.port s.d else s.port 0
def tip (r : Bool) (u : U) : Copy P Y :=
  ((s.panel (s.lastRow r),s.level (s.lastRow r) u),s.side r)
theorem last_le (r : Bool) : s.lastRow r ≤ s.d := by cases r <;> simp [lastRow]
theorem tip_eq (m : Copy P Y → Option (Copy P Y)) (u : U) (r : Bool) :
    s.tip r u = endCopy (matchOf m) (s.entry u) s.d r := by cases r <;> rfl

def owns (r : Bool) (t : Copy P Y) : Prop := ∃ u, s.dom u ∧ s.tip r u = t
def onRow (i : Nat) (v : P × Y) : Prop := ∃ u, s.dom u ∧ (s.entry u i).1 = v

theorem tip_row {r : Bool} {t : Copy P Y} (h : s.owns r t) :
    s.onRow (s.lastRow r) t.1 := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u,hu,rfl⟩

/-- Equality of the row index alone does not distinguish both slots of
a one-row strip. The physical port does. -/
theorem resolve {u v : U} {r q : Bool} (hu : s.dom u) (hv : s.dom v)
    (same : s.lastRow r = s.lastRow q) (eq : s.tip r u = s.tip q v) :
    r = q ∧ u = v := by
  have tag : s.side r = s.side q := congrArg Prod.snd eq
  have rq : r = q := by
    cases r <;> cases q <;> try rfl
    · change 0 = s.d at same
      simp [side,← same] at tag
    · change s.d = 0 at same
      simp [side,same] at tag
  subst q
  exact ⟨rfl,s.inject _ (s.last_le _) _ _ hu hv (congrArg (fun t => t.1.2) eq)⟩

theorem track_convex (r : Bool) (panel : P) (side : Bool) :
    ConvexI (fun y => s.owns r ((panel,y),side)) := by
  rintro x y z ⟨u,hu,eu⟩ ⟨v,hv,ev⟩ xy yz
  have left : s.level (s.lastRow r) u = x := congrArg (fun t => t.1.2) eu
  have right : s.level (s.lastRow r) v = z := congrArg (fun t => t.1.2) ev
  obtain ⟨w,hw,ew⟩ := s.image _ (s.last_le r) ⟨_,hu,left⟩ ⟨_,hv,right⟩ xy yz
  have ht : s.side r = side := congrArg Prod.snd eu
  exact ⟨w,hw,Prod.ext (Prod.ext (congrArg (fun t => t.1.1) eu) ew) ht⟩

end Strip

/-- The structural hypotheses before choosing any atoms. Separation
concerns individual rows of the old panel partition, not the end slots. -/
structure Layer (U P Y : Type) [LE U] [LE Y] (N : Nat)
    (mate : Copy P Y → Option (Copy P Y)) where
  rows : Fin N → Strip U P Y
  separate : ∀ s i t k u v, i ≤ (rows s).d → k ≤ (rows t).d →
    (rows s).dom u → (rows t).dom v → (s ≠ t ∨ i ≠ k) →
    ((rows s).entry u i).1 ≠ ((rows t).entry v k).1
  links : ∀ s u, (rows s).dom u → ∀ i, i < (rows s).d →
    mate (flip ((rows s).entry u i)) = some ((rows s).entry u (i+1)) ∧
    mate ((rows s).entry u (i+1)) = some (flip ((rows s).entry u i))
  cyclicWords : Fin N → Word (Copy P Y) → Prop

namespace Layer
variable (L : Layer U P Y N mate)
def rowAt (s : Fin N) (i : Nat) (u : U) (v : P × Y) :=
  i ≤ (L.rows s).d ∧ (L.rows s).dom u ∧ ((L.rows s).entry u i).1 = v

def covered (v : P × Y) := ∃ s i u, L.rowAt s i u v
def pathOnly (v : P × Y) := ∀ s i u, L.rowAt s i u v → (L.rows s).cyclic = false

def terminalAt (l : Slot N) (t : Copy P Y) :=
  (L.rows l.1).cyclic = false ∧ (L.rows l.1).owns l.2 t

theorem row_unique {s t : Fin N} {i k : Nat} {u w : U} {v : P × Y}
    (a : L.rowAt s i u v) (b : L.rowAt t k w v) : s = t ∧ i = k ∧ u = w := by
  have eq := a.2.2.trans b.2.2.symm
  have ne := fun h => L.separate s i t k u w a.1 b.1 a.2.1 b.2.1 h eq
  have st : s = t := Classical.byContradiction (fun h => ne (Or.inl h))
  have ik : i = k := Classical.byContradiction (fun h => ne (Or.inr h))
  subst t k
  exact ⟨rfl,rfl,(L.rows s).inject i a.1 _ _ a.2.1 b.2.1 (congrArg Prod.snd eq)⟩

theorem terminal_row {s : Fin N} {r : Bool} {u : U} (hu : (L.rows s).dom u) :
    L.rowAt s ((L.rows s).lastRow r) u ((L.rows s).tip r u).1 :=
  ⟨(L.rows s).last_le r,hu,rfl⟩

theorem terminal_unique {l l' : Slot N} {t : Copy P Y}
    (h : L.terminalAt l t) (g : L.terminalAt l' t) : l = l' := by
  obtain ⟨s,r⟩ := l
  obtain ⟨q,b⟩ := l'
  obtain ⟨_,u,hu,rfl⟩ := h
  obtain ⟨_,v,hv,eq⟩ := g
  have a := L.terminal_row (s:=s) (r:=r) hu
  have c := L.terminal_row (s:=q) (r:=b) hv
  change (L.rows q).tip b v = (L.rows s).tip r u at eq
  rw [eq] at c
  obtain ⟨rfl,same,_⟩ := L.row_unique a c
  exact Prod.ext rfl ((L.rows _).resolve hu hv same eq.symm).1
/-- A free copy at a path vertex is an end slot. At a vertex inside
the list, both copies are matched to neighboring rows. -/
theorem terminal_exists {t : Copy P Y} (cov : L.covered t.1)
    (path : L.pathOnly t.1) (free : mate t = none) : ∃ l, L.terminalAt l t := by
  obtain ⟨s,i,u,h⟩ := cov
  have openPath := path s i u h
  obtain ⟨hi,hu,hv⟩ := h
  by_cases eq : ((L.rows s).entry u i).2 = t.2
  · have te : (L.rows s).entry u i = t := Prod.ext hv eq
    cases i with
    | zero => exact ⟨(s,false),openPath,u,hu,te⟩
    | succ i =>
      have link := (L.links s u hu i hi).2
      rw [te,free] at link
      contradiction
  · have te : flip ((L.rows s).entry u i) = t := by
      refine Prod.ext hv ?_
      change (!((L.rows s).entry u i).2) = t.2
      cases e : ((L.rows s).entry u i).2 <;> cases et : t.2 <;> simp_all
    have last : i = (L.rows s).d := by
      by_cases l : i < (L.rows s).d
      · have link := (L.links s u hu i l).1
        rw [te,free] at link
        contradiction
      · omega
    subst i
    exact ⟨(s,true),openPath,u,hu,te⟩

def pathOffer (w : Word (Copy P Y)) : Prop :=
  ∃ s, (L.rows s).cyclic = false ∧ ∃ u, (L.rows s).dom u ∧ ∃ r x y,
    outward (matchOf mate) ((L.rows s).entry u) (L.rows s).d r = x ++ (w ++ y)

def touches (s : Fin N) (t : Copy P Y) := ∃ i u, L.rowAt s i u t.1

/-- We need no phase data for old cyclic words. All used vertices must
lie on the cyclic list. The raw permission can be arbitrary. -/
def loopOffer (w : Word (Copy P Y)) : Prop :=
  ∃ s, (L.rows s).cyclic = true ∧ (L.cyclicWords s w ∨ L.cyclicWords s (back w)) ∧
    ∀ e ∈ w, L.touches s e.1 ∧ L.touches s e.2

def offer (w : Word (Copy P Y)) : Prop := w = [] ∨ L.pathOffer w ∨ L.loopOffer w

theorem reverse {w : Word (Copy P Y)} (h : L.offer w) : L.offer (back w) := by
  rcases h with rfl|⟨s,hs,u,hu,r,x,y,eq⟩|⟨s,hs,hw,touch⟩
  · exact Or.inl rfl
  · refine Or.inr (Or.inl ⟨s,hs,u,hu,!r,back y,back x,?_⟩)
    have rev : outward (matchOf mate) ((L.rows s).entry u) (L.rows s).d (!r) =
        back (outward (matchOf mate) ((L.rows s).entry u) (L.rows s).d r) := by
      cases r <;> simp [outward,back_back]
    rw [rev,eq]
    simp [back]
  · refine Or.inr (Or.inr ⟨s,hs,?_,?_⟩)
    · rw [back_back]
      exact hw.symm
    · intro e he
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      exact (touch f (List.mem_reverse.mp hf)).symm

/-- The complete old list is offered in the outward orientation. -/
theorem complete {l : Slot N} {t : Copy P Y} (h : L.terminalAt l t) :
    ∃ w, L.offer w ∧ Follows (matchOf mate) t w ∧ w.length = (L.rows l.1).d := by
  obtain ⟨path,u,hu,rfl⟩ := h
  let v := outward (matchOf mate) ((L.rows l.1).entry u) (L.rows l.1).d l.2
  refine ⟨v,Or.inr (Or.inl ⟨_,path,u,hu,l.2,[],[],by simp [v]⟩),?_,outward_length ..⟩
  rw [Strip.tip_eq _ mate]
  exact outward_follows flip_flip (L.links _ u hu) _

/-- Locate the source of an offered nonempty word. It may be an internal
row of a longer list. Its vertex still belongs to one old row only. -/
theorem source {s : Fin N} {i : Nat} {u : U} {t : Copy P Y}
    (a : L.rowAt s i u t.1) (openPath : (L.rows s).cyclic = false)
    {e : Copy P Y × Copy P Y} {w : Word (Copy P Y)}
    (h : L.offer (e :: w)) (eq : e.1 = flip t) :
    (e :: w).length ≤ (L.rows s).d := by
  have vert : e.1.1 = t.1 := by rw [eq]; rfl
  rcases h with h|⟨q,_,v,hv,r,x,y,full⟩|⟨q,hcyc,_,inside⟩
  · contradiction
  · have mem : e ∈ outward (matchOf mate) ((L.rows q).entry v) (L.rows q).d r := by
      rw [full]; simp
    obtain ⟨k,hk,src⟩ := source_row mem
    have vr : ((L.rows q).entry v k).1 = t.1 := by
      rcases src with he|he <;> rw [he] at vert <;> exact vert
    have same := (L.row_unique (t:=q) (k:=k) (w:=v) a ⟨hk,hv,vr⟩).1
    have len := congrArg List.length full
    rw [outward_length,List.length_append,List.length_append] at len
    rw [same]
    omega
  · obtain ⟨k,v,hv⟩ := (inside e (by simp)).1
    rw [vert] at hv
    rw [(L.row_unique a hv).1] at openPath
    simp [openPath] at hcyc

theorem outward_bound {l : Slot N} {t : Copy P Y} (h : L.terminalAt l t)
    (w : Word (Copy P Y)) (off : L.offer w) (walk : Follows (matchOf mate) t w) :
    w.length ≤ (L.rows l.1).d := by
  cases w with
  | nil => exact Nat.zero_le _
  | cons e w =>
    obtain ⟨path,u,hu,rfl⟩ := h
    exact L.source (L.terminal_row (s:=l.1) (r:=l.2) hu) path off walk.1

theorem every_prefix {l : Slot N} {t : Copy P Y} (h : L.terminalAt l t) :
    ∃ w, L.offer w ∧ Follows (matchOf mate) t w ∧ w.length = (L.rows l.1).d ∧
      ∀ v, L.offer v → Follows (matchOf mate) t v → ∃ y, w = v ++ y := by
  obtain ⟨w,hw,walk,len⟩ := L.complete h
  exact ⟨w,hw,walk,len,fun v hv follows =>
    common_prefix follows walk (by rw [len]; exact L.outward_bound h v hv follows)⟩

end Layer
end MISR.Walk.Overlay
