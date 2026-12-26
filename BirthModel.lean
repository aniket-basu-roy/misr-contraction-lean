module
public import BirthObstruction
@[expose] public section

/-! A one-row cycle with a nonempty native grid and a physical jump. -/
namespace MISR.Integration.Destination.Native.Model
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open Lax610153.Returns
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic

noncomputable section
def pin (b : Bool) (x : ℝ) : Tick := ((∅,x),b)
def arrow (t : ℝ) := (pin true t,pin false (t+1))
def turn (e : Tick × Tick) := ∃ t, e = arrow t ∨ e = (arrow t).swap

def unitMap : ℝ ≃o ℝ where
  toFun x := x + 1
  invFun x := x - 1
  left_inv x := add_sub_cancel_right x 1
  right_inv x := sub_add_cancel x 1
  map_rel_iff' := by intro a b; exact add_le_add_iff_right 1

def grid (t : ℝ) : Opened.Grid ℝ where
  f := unitMap
  z j := t + j
  trans := lt_trans
  irr := lt_irrefl
  mono _ _ := unitMap.lt_iff_lt
  step i := by simp [unitMap,add_assoc]
  rise i := by simp

def voters (m : ℕ) : Versions m := ⟨m,id,fun _ _ _ _ h => h,fun _ h => h⟩
def emptyMate : Tick → Option Tick := fun _ => none
def flags : Classifier Tick := fun _ => true
def blank : Offers Tick := fun _ w => w = []

variable {m : ℕ} (pos : 0 < m) (t : ℝ)

def sys (pos : 0 < m) (t : ℝ) :
    Opened.System ℝ Tick Unit m blank (matchOf emptyMate) flags where
  grid _ := grid t
  width _ := m
  pin _ := pin
  unique := by
    intro b c r q x y i j _ _ _ _ same
    exact ⟨Subsingleton.elim _ _,congrArg Prod.snd same,congrArg (fun z : Tick => z.1.2) same⟩
  prim _ _ := []
  d _ := 0
  family _ := voters m
  omitted _ := 0
  omit_lt _ := pos
  empty _ _ := rfl
  old := by
    intro _ _ _ _ _ r
    have eq : (if r then back ([] : Word Tick) else []) = [] := by cases r <;> rfl
    dsimp only
    rw [eq]
    exact ⟨rfl,rfl,True.intro,rfl,rfl,fun _ _ => rfl,fun j hj out =>
      (out j hj rfl).elim⟩
  fresh := by intros; exact ⟨rfl,rfl⟩

def strip : Strip ℝ (Set Cell) ℝ where
  dom _ := True
  convex := fun _ _ _ _ _ _ _ => trivial
  d := 0
  panel _ := ∅
  port _ := false
  level _ := id
  oriented _ _ := .inl fun _ _ _ _ h => h
  inject _ _ _ _ _ _ h := h
  image _ _ := fun _ b _ _ _ _ _ => ⟨b,trivial,rfl⟩
  cyclic := true

theorem jumpTurn (Q : Opened.Run (sys pos t)) (i : ℕ) (hi : i < Q.n) : turn (Q.jump i) := by
  cases rev : Q.rev with
  | false =>
    have eq : Q.cell (i+1) = Q.cell i + 1 := by simp [Opened.Run.cell,rev,Nat.add_assoc]
    have st : Q.point (i+1) = Q.point i + 1 := by
      rw [Opened.Run.point,eq,Opened.Grid.orbit]; rfl
    refine ⟨Q.point i,.inl ?_⟩
    rw [Opened.Run.jump,Opened.Run.exit,Opened.Run.entry,rev,st]
    rfl
  | true =>
    have eq : Q.cell i = Q.cell (i+1) + 1 := by
      unfold Opened.Run.n at hi
      simp only [Opened.Run.cell,rev,ite_true]
      omega
    have st : Q.point i = Q.point (i+1) + 1 := by
      rw [Opened.Run.point,eq,Opened.Grid.orbit]; rfl
    refine ⟨Q.point (i+1),.inr ?_⟩
    rw [Opened.Run.jump,Opened.Run.exit,Opened.Run.entry,rev,st]
    rfl

def book (pos : 0 < m) (t : ℝ) (v : ℕ) : Book m v strip where
  K := Unit
  A := blank
  M := matchOf emptyMate
  F := flags
  opposite := rfl
  system := sys pos t
  turn := turn
  unturn := by rintro e ⟨x,rfl|rfl⟩; exact ⟨x,.inr rfl⟩; exact ⟨x,.inl rfl⟩
  fswap _ := rfl
  ends := by
    rintro e ⟨x,rfl|rfl⟩ z (rfl|rfl)
    · exact ⟨x,true,trivial,trivial,rfl⟩
    · exact ⟨x+1,false,trivial,trivial,rfl⟩
    · exact ⟨x+1,false,trivial,trivial,rfl⟩
    · exact ⟨x,true,trivial,trivial,rfl⟩
  cold := by
    rintro _ ⟨_,_,_,i,lt,_⟩
    exact (Nat.not_lt_zero i lt).elim
  hot _ _ := rfl
  motion := by
    intro Q _ e he
    obtain ⟨j,hj,rfl⟩ := Q.singleJump he rfl
    exact .inr (jumpTurn pos t Q j hj)

def layer (pos : 0 < m) (t : ℝ) (v : ℕ) : Space 1 emptyMate where
  rows _ := strip
  separate := by
    intro s i r j u v hi hj _ _ ne
    change i ≤ 0 at hi
    change j ≤ 0 at hj
    exact (ne.elim (fun h => h (Subsingleton.elim _ _)) (fun h => h (by omega))).elim
  links := fun _ _ _ i hi => (Nat.not_lt_zero i hi).elim
  cyclicWords _ := (book pos t v).legal

end
end MISR.Integration.Destination.Native.Model
