module
public import RowLayout
public import Terminal

/-!
# Opposite ends of old paths

Together relates all copies on the same row list at one parameter.
Across relates the opposite terminal slots of a noncyclic path.
Free far ends are unique even across different versions.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Layer

variable {U P Y : Type} [LE U] [LE Y] {N : Nat}
  {mate : Copy P Y → Option (Copy P Y)}
  {L L' : Layer U P Y N mate} {a b c : Copy P Y} {l l' : Slot N}

def Across (L : Layer U P Y N mate) (a b : Copy P Y) : Prop :=
  ∃ (k : Fin N) (u : U) (r : Bool), (L.rows k).cyclic = false ∧ (L.rows k).dom u ∧
    (L.rows k).tip r u = a ∧ (L.rows k).tip (!r) u = b

theorem Across.symm (h : L.Across a b) : L.Across b a := by
  obtain ⟨k,u,r,hk,hu,ha,hb⟩ := h
  exact ⟨k,u,!r,hk,hu,hb,by rw [Bool.not_not]; exact ha⟩

theorem Across.left (h : L.Across a b) : ∃ l, L.terminalAt l a := by
  obtain ⟨k,u,r,hk,hu,ha,_⟩ := h
  exact ⟨(k,r),hk,u,hu,ha⟩

theorem Across.right (h : L.Across a b) : ∃ l, L.terminalAt l b :=
  h.symm.left

theorem Across.ne (h : L.Across a b) : a ≠ b := by
  obtain ⟨k,u,r,hk,hu,rfl,rfl⟩ := h
  intro eq
  have e := L.terminal_unique (l:=(k,r)) (l':=(k,!r))
    ⟨hk,u,hu,eq⟩ ⟨hk,u,hu,rfl⟩
  have bo : r = !r := congrArg Prod.snd e
  cases r <;> contradiction

theorem Across.same (h : L.Across a b) (g : L.Across a c) : b = c := by
  obtain ⟨k,u,r,_,hu,ea,eb⟩ := h
  obtain ⟨t,v,q,_,hv,fa,fc⟩ := g
  have own := L.terminal_row (s:=k) (r:=r) hu
  have own' := L.terminal_row (s:=t) (r:=q) hv
  rw [ea] at own
  rw [fa] at own'
  obtain ⟨rfl,rows,rfl⟩ := L.row_unique own own'
  obtain ⟨rfl,_⟩ := (L.rows _).resolve hu hv rows (ea.trans fa.symm)
  exact eb.symm.trans fc

/-- The entire list, including an empty word on a one-row path. -/
theorem Across.word (h : L.Across a b) :
    ∃ w, L.offer w ∧ Follows (matchOf mate) a w ∧ terminal (matchOf mate) a w = b := by
  obtain ⟨k,u,r,hk,hu,rfl,rfl⟩ := h
  let w := outward (matchOf mate) ((L.rows k).entry u) (L.rows k).d r
  refine ⟨w,Or.inr (Or.inl ⟨k,hk,u,hu,r,[],[],by simp [w]⟩),?_⟩
  rw [Strip.tip_eq _ mate, Strip.tip_eq _ mate]
  exact ⟨outward_follows flip_flip (L.links _ u hu) _,
    outward_terminal flip_flip (L.links _ u hu) _⟩

/-- A globally free copy admits no further step in the common matching.
The two old paths cannot differ even when their versions cut other paths
differently, or when the two lists use reversed orientations. -/
theorem Across.unique (h : L.Across a b) (g : L'.Across a c)
    (fb : mate b = none) (fc : mate c = none) : b = c := by
  obtain ⟨w,_,hw,ew⟩ := h.word
  obtain ⟨v,_,hv,ev⟩ := g.word
  have eq : w = v := by
    rcases Nat.le_total w.length v.length with le|le
    · exact (TerminalTrace.stopped_eq hw hv (by rw [ew]; exact fb) le).symm
    · exact TerminalTrace.stopped_eq hv hw (by rw [ev]; exact fc) le
  exact ew.symm.trans ((congrArg (terminal (matchOf mate) a) eq).trans ev)

def Together (L : Layer U P Y N mate) (a b : Copy P Y) : Prop :=
  ∃ k i t u, L.rowAt k i u a.1 ∧ L.rowAt k t u b.1

theorem Together.symm (h : L.Together a b) : L.Together b a := by
  obtain ⟨k,i,t,u,ha,hb⟩ := h
  exact ⟨k,t,i,u,hb,ha⟩

theorem Together.trans (h : L.Together a b) (g : L.Together b c) :
    L.Together a c := by
  obtain ⟨k,i,t,u,ha,hb⟩ := h
  obtain ⟨s,j,q,v,hb',hc⟩ := g
  obtain ⟨rfl,_,rfl⟩ := L.row_unique hb hb'
  exact ⟨k,i,q,u,ha,hc⟩

theorem terminalAt.together (ha : L.terminalAt l a) : L.Together a a := by
  obtain ⟨_,u,hu,rfl⟩ := ha
  have row := L.terminal_row (s:=l.1) (r:=l.2) hu
  exact ⟨_,_,_,_,row,row⟩

theorem Across.together (h : L.Across a b) : L.Together a b := by
  obtain ⟨k,u,r,_,hu,rfl,rfl⟩ := h
  exact ⟨k,_,_,u,L.terminal_row (r:=r) hu,L.terminal_row (r:=!r) hu⟩

/-- An arbitrary copy at an internal row is not a terminal. At two
terminals, membership in the same old path has just two possibilities. -/
theorem Together.iff_ends (ha : L.terminalAt l a) (hb : L.terminalAt l' b) :
    L.Together a b ↔ a = b ∨ L.Across a b := by
  constructor
  · obtain ⟨k,r⟩ := l
    obtain ⟨t,q⟩ := l'
    obtain ⟨hk,u,hu,rfl⟩ := ha
    obtain ⟨_,v,hv,rfl⟩ := hb
    rintro ⟨s,i,j,w,xa,xb⟩
    obtain ⟨rfl,_,rfl⟩ := L.row_unique (L.terminal_row (s:=k) (r:=r) hu) xa
    obtain ⟨rfl,_,rfl⟩ := L.row_unique (L.terminal_row (s:=t) (r:=q) hv) xb
    by_cases eq : r = q
    · subst q; exact Or.inl rfl
    · have op : (!r) = q := by cases r <;> cases q <;> first | rfl | contradiction
      exact Or.inr ⟨_,_,r,hk,hu,rfl,by rw [op]⟩
  · rintro (rfl|h)
    · exact ha.together
    · exact h.together

end MISR.Walk.Overlay.Layer

