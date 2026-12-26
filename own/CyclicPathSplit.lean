module
public import CyclicPath

/-! # Splitting a directed list at missing edges and separated switches

The scan reads the source from the right. It holds its first still-open
fragment apart from the nonempty fragments already separated by breaks.
No injectivity or order hypotheses are required by this procedure.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
variable {P X : Type}
    {T : Copy P X → Option (Copy P X)} {src dst u : Word (Copy P X)}
    {e f : Copy P X × Copy P X}

def send (T : Copy P X → Option (Copy P X)) (e : Copy P X × Copy P X) :=
  match T e.1, T e.2 with
  | some a, some b => some (a,b)
  | _, _ => none

theorem send_iff : send T e = some f ↔ Sent T e f := by
  obtain ⟨a,b⟩ := f
  cases x : T e.1 <;> cases y : T e.2 <;> simp [send,x,y,Sent]

def Leading (T : Copy P X → Option (Copy P X)) (src dst : Word (Copy P X)) :=
  Switches flip dst ∧ ∃ v y, src = v ++ y ∧ Carries T v dst

theorem leading_nil : Leading T src [] :=
  ⟨True.intro,[],src,rfl,True.intro⟩

theorem leading_cons :
    Leading T (e :: src) (f :: dst) ↔
      send T e = some f ∧ Switches flip (f :: dst) ∧ Leading T src dst := by
  constructor
  · rintro ⟨h,v,y,eq,carry⟩
    cases v with
    | nil => contradiction
    | cons a v =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ⟨send_iff.mpr ⟨carry.1,carry.2.1⟩,h,switches_drop [f] dst h,v,y,rfl,carry.2.2⟩
  · rintro ⟨s,h,_,v,y,rfl,carry⟩
    exact ⟨h,e :: v,y,rfl,(send_iff.mp s).1,(send_iff.mp s).2,carry⟩

theorem along_cons :
    Along T (e :: src) dst ↔ Leading T (e :: src) dst ∨ Along T src dst := by
  constructor
  · intro h
    obtain ⟨v,⟨x,y,eq⟩,carry⟩ := h.factor
    cases x with
    | nil => exact .inl ⟨h.1,v,y,eq,carry⟩
    | cons a x => exact .inr (along_of_factor h.1 ⟨x,y,(List.cons.inj eq).2⟩ carry)
  · rintro (⟨sw,v,y,eq,carry⟩|h)
    · exact along_of_factor sw ⟨[],y,eq⟩ carry
    · obtain ⟨v,⟨x,y,eq⟩,carry⟩ := h.factor
      exact along_of_factor h.1 ⟨e :: x,y,congrArg (e :: ·) eq⟩ carry

def flushList {C : Type} : Word C → List (Word C) → List (Word C)
  | [], rest => rest
  | f :: p, rest => (f :: p) :: rest

variable [DecidableEq P] [DecidableEq X]

def joins (f : Copy P X × Copy P X) : Word (Copy P X) → Bool
  | [] => true
  | g :: _ => decide (flip f.2 = g.1)

def place (z : Option (Copy P X × Copy P X)) (p : Word (Copy P X))
    (rest : List (Word (Copy P X))) : Word (Copy P X) × List (Word (Copy P X)) :=
  match z with
  | none => ([],flushList p rest)
  | some f => if joins f p then (f :: p,rest) else ([f],flushList p rest)

def scan (T : Copy P X → Option (Copy P X)) :
    Word (Copy P X) → Word (Copy P X) × List (Word (Copy P X))
  | [] => ([],[])
  | e :: src =>
    let p := scan T src
    place (send T e) p.1 p.2

def splitPath (T : Copy P X → Option (Copy P X)) (src : Word (Copy P X)) :=
  let p := scan T src
  flushList p.1 p.2

private theorem joins_iff (sw : Switches flip dst) :
    joins f dst = true ↔ Switches flip (f :: dst) := by
  cases dst <;> simp [joins,Switches,sw]

theorem leading_iff :
    Leading T src dst ↔ ∃ y, (scan T src).1 = dst ++ y := by
  induction src generalizing dst with
  | nil =>
    constructor
    · rintro ⟨_,v,y,eq,carry⟩
      obtain ⟨rfl,_⟩ := List.append_eq_nil_iff.mp eq.symm
      have len := carry.length_eq
      cases dst <;> simp [scan] at *
    · rintro ⟨y,eq⟩
      have nil := (List.append_eq_nil_iff.mp (show dst ++ y = [] from eq.symm)).1
      rw [nil]
      exact leading_nil
  | cons e s ih =>
    let p := (scan T s).1
    have full : Leading T s p := ih.mpr ⟨[],(List.append_nil _).symm⟩
    cases dst with
    | nil => exact ⟨fun _ => ⟨_,rfl⟩,fun _ => leading_nil⟩
    | cons f t =>
      rw [leading_cons,scan]
      cases h : send T e with
      | none => simp [place]
      | some g =>
        cases j : joins g p with
        | true =>
          have sw := (joins_iff full.1).mp j
          dsimp only [place]
          rw [ite_eq_left j]
          simp only [List.cons_append, List.cons.injEq, Option.some.injEq]
          constructor
          · rintro ⟨rfl,_,hs⟩
            obtain ⟨y,eq⟩ := ih.mp hs
            exact ⟨y,rfl,eq⟩
          · rintro ⟨y,rfl,eq⟩
            have ep : p = t ++ y := eq
            rw [ep] at sw
            exact ⟨rfl,switches_take (_ :: t) y sw,ih.mpr ⟨y,eq⟩⟩
        | false =>
          dsimp only [place]
          rw [ite_eq_right (show joins g p ≠ true by simp [j])]
          simp only [List.cons_append,List.cons.injEq,Option.some.injEq]
          constructor
          · rintro ⟨rfl,sw,hs⟩
            obtain ⟨y,eq⟩ := ih.mp hs
            cases t with
            | nil => exact ⟨[],rfl,rfl⟩
            | cons a u =>
              have ep : p = a :: (u ++ y) := eq
              rw [ep,joins,decide_eq_true sw.1] at j
              contradiction
          · rintro ⟨y,rfl,eq⟩
            have nil := (List.append_eq_nil_iff.mp eq.symm).1
            rw [nil]
            exact ⟨rfl,True.intro,leading_nil⟩

def HasFactor {C : Type} (dst : Word C) (ps : List (Word C)) :=
  dst = [] ∨ ∃ p ∈ ps, ∃ x y, p = x ++ (dst ++ y)

private theorem factor_flush {C : Type} (p dst : Word C) (ps : List (Word C)) :
    HasFactor dst (flushList p ps) ↔ (∃ x y, p = x ++ (dst ++ y)) ∨ HasFactor dst ps := by
  cases p with
  | nil =>
    refine ⟨Or.inr,?_⟩
    rintro (⟨x,y,eq⟩|h)
    · simp at eq
      exact .inl eq.2.1
    · exact h
  | cons f p =>
    constructor
    · rintro (nil|⟨t,mem,x,y,eq⟩)
      · exact .inr (.inl nil)
      rcases List.mem_cons.mp mem with rfl|tail
      · exact .inl ⟨x,y,eq⟩
      · exact .inr (.inr ⟨_,tail,x,y,eq⟩)
    · rintro (⟨x,y,eq⟩|nil|⟨t,mem,x,y,eq⟩)
      · exact .inr ⟨_,List.mem_cons_self, x,y,eq⟩
      · exact .inl nil
      · exact .inr ⟨t,List.mem_cons_of_mem _ mem,x,y,eq⟩

private theorem factor_cons {C : Type} (f : C × C) (p dst : Word C) :
    (∃ x y, f :: p = x ++ (dst ++ y)) ↔
      (∃ y, f :: p = dst ++ y) ∨ ∃ x y, p = x ++ (dst ++ y) := by
  constructor
  · rintro ⟨(_|⟨g,x⟩),y,eq⟩
    · exact Or.inl ⟨y,eq⟩
    · exact Or.inr ⟨x,y,(List.cons.inj eq).2⟩
  · rintro (⟨y,eq⟩|⟨x,y,eq⟩)
    · exact ⟨[],y,eq⟩
    · exact ⟨f :: x,y,congrArg (f :: ·) eq⟩

private theorem emitted_cons :
    HasFactor dst (splitPath T (e :: src)) ↔
    (∃ y, (scan T (e :: src)).1 = dst ++ y) ∨ HasFactor dst (splitPath T src) := by
  unfold splitPath
  dsimp only
  rw [scan]
  cases send T e with
  | none =>
    dsimp only [place,flushList]
    refine ⟨Or.inr,?_⟩
    rintro (⟨y,eq⟩|h)
    · exact .inl (List.append_eq_nil_iff.mp eq.symm).1
    · exact h
  | some g =>
    dsimp only [place]
    split
    · simp only [factor_flush,factor_cons,or_assoc]
    · dsimp only
      rw [factor_flush,factor_cons]
      refine ⟨?_,fun h => h.imp_left Or.inl⟩
      rintro ((h|⟨x,y,eq⟩)|h)
      · exact Or.inl h
      · simp at eq
        exact .inr (.inl eq.2.1)
      · exact Or.inr h

/-- Every nonempty factor of an emitted path uses successive surviving
edges. Conversely every such switched walk is retained. -/
theorem along_iff_split :
    Along T src dst ↔ dst = [] ∨ ∃ p ∈ splitPath T src, ∃ x y, p = x ++ (dst ++ y) := by
  change Along T src dst ↔ HasFactor dst (splitPath T src)
  induction src with
  | nil =>
    constructor
    · rintro ⟨_,s,h,_⟩
      exact .inl (List.length_eq_zero_iff.mp (by simp only [List.length_nil] at h; omega))
    · rintro (rfl|⟨p,mem,_⟩)
      · exact ⟨True.intro,0,Nat.le_refl _,fun _ n => by simp at n⟩
      · contradiction
  | cons e src ih => rw [along_cons,leading_iff,emitted_cons,ih]

end MISR.Walk.Overlay.Cyclic
