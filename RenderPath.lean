module
public import ResChart
public import Drawings
public import Lax610153Proofs.ChosenOrientation
public import Lax610153Proofs.ReflectStop
@[expose] public section

/-! Read a rebuilt path list as a complete Lax path. The common panel
record provides the orientation test and all piecewise linear clocks. -/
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

abbrev Up := Lax610153.Strips.Strip

def path (L : Space n mate) (x y : Tick) : Prop :=
  ∃ j, (L.rows j).cyclic = false ∧ ∃ t, (L.rows j).dom t ∧ (L.rows j).Adj t x y

def pathDomain (L : Space n mate) := {x : Tick | L.covered x.1 ∧ L.pathOnly x.1}

def Common (_L : Space n mate) (r : Record A m s) :=
  ∀ x y, mate x = some y → r.P x y

theorem only (h : L.rowAt j i t x.1) (plain : (L.rows j).cyclic = false) :
    L.pathOnly x.1 := by
  intro k a u g
  rwa [← (L.row_unique h g).1]

theorem path_read (e : path L x y) : L.Primitive x y ∧ L.pathOnly x.1 := by
  obtain ⟨a,p,u,hu,link⟩ := e
  refine ⟨⟨a,u,hu,link⟩,?_⟩
  obtain ⟨k,hk,⟨rfl,_⟩|⟨rfl,_⟩⟩ := link
  · exact only (j:=a) (i:=k) (t:=u) ⟨hk.le,hu,rfl⟩ p
  · exact only (j:=a) (i:=k+1) (t:=u) ⟨hk,hu,rfl⟩ p

theorem path_reverse (e : path L x y) : path L y x := by
  obtain ⟨a,p,u,hu,k,hk,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := e
  · exact ⟨a,p,u,hu,k,hk,.inr ⟨rfl,rfl⟩⟩
  · exact ⟨a,p,u,hu,k,hk,.inl ⟨rfl,rfl⟩⟩

theorem path_sub (common : Common L r) (e : path L x y) : r.P x y :=
  common x y (path_read e).1.used

theorem paired (common : Common L r) : Paired (path L) :=
  ⟨fun _ _ => path_reverse,⟨fun _ _ _ a b => r.pairs.matching.1 _ _ _ (path_sub common a)
    (path_sub common b),fun _ _ _ a b => r.pairs.matching.2 _ _ _ (path_sub common a)
    (path_sub common b)⟩,fun _ e => r.pairs.different _ (path_sub common e)⟩

private theorem no_flip (x : Tick) : x ≠ flip x := by
  intro eq
  have b : x.2 = !x.2 := congrArg Prod.snd eq
  cases h : x.2 <;> simp [h] at b

theorem left_stop (d : (L.rows j).dom t) : stop (path L) ((L.rows j).entry t 0) := by
  rintro y ⟨a,_,u,hu,k,hk,⟨eq,_⟩|⟨eq,_⟩⟩
  · have same := L.row_unique (s:=j) (i:=0) (u:=t) (t:=a) (k:=k) (w:=u)
      ⟨Nat.zero_le _,d,rfl⟩ ⟨hk.le,hu,by have h := congrArg Prod.fst eq.symm; exact h⟩
    obtain ⟨rfl,rfl,rfl⟩ := same
    exact no_flip _ eq
  · have same := L.row_unique (s:=j) (i:=0) (u:=t) (t:=a) (k:=k+1) (w:=u)
      ⟨Nat.zero_le _,d,rfl⟩ ⟨hk,hu,by have h := congrArg Prod.fst eq.symm; exact h⟩
    exact Nat.zero_ne_add_one _ same.2.1

theorem right_stop (d : (L.rows j).dom t) :
    stop (path L) (flip ((L.rows j).entry t (L.rows j).d)) := by
  rintro y ⟨a,_,u,hu,k,hk,⟨eq,_⟩|⟨eq,_⟩⟩
  · have same := L.row_unique (s:=j) (i:=(L.rows j).d) (u:=t) (t:=a) (k:=k) (w:=u)
      ⟨le_rfl,d,rfl⟩ ⟨hk.le,hu,by have h := congrArg Prod.fst eq.symm; exact h⟩
    obtain ⟨rfl,rfl,_⟩ := same
    exact lt_irrefl _ hk
  · have same := L.row_unique (s:=j) (i:=(L.rows j).d) (u:=t) (t:=a) (k:=k+1) (w:=u)
      ⟨le_rfl,d,rfl⟩ ⟨hk,hu,by have h := congrArg Prod.fst eq.symm; exact h⟩
    obtain ⟨rfl,same,rfl⟩ := same
    rw [← same] at eq
    exact no_flip _ eq.symm

def forward (S : Physical) (t : ℝ) (i : ℕ) : Tick := other (S.entry t i)

theorem complete_forward (d : (L.rows j).dom t) (p : (L.rows j).cyclic = false) :
    complete (path L) (L.rows j).d (forward (L.rows j) t) := by
  refine ⟨?_,?_,right_stop d⟩
  · intro i hi
    exact ⟨j,p,t,d,i,hi,.inl ⟨rfl,twice _⟩⟩
  · rw [forward,twice]
    exact left_stop d

def readList (S : Physical) (b : Bool) (t : ℝ) : ℕ → Tick :=
  if b then flipPath S.d (forward S t) else forward S t

def index (S : Physical) (b : Bool) (i : ℕ) := if b then S.d - i else i

theorem index_le {S : Physical} (b : Bool) (hi : i ≤ S.d) : index S b i ≤ S.d := by
  cases b
  · exact hi
  · exact Nat.sub_le _ _

theorem index_inv {S : Physical} (b : Bool) (hi : i ≤ S.d) : index S b (index S b i) = i := by
  cases b
  · rfl
  · exact Nat.sub_sub_self hi

theorem read_vertex (S : Physical) (b : Bool) (t : ℝ) (i : ℕ) :
    (readList S b t i).1 = (S.entry t (index S b i)).1 := by
  cases b <;> rfl

theorem read_copy (S : Physical) (b : Bool) (t u : ℝ) (i : ℕ) :
    sameCopy (readList S b t i) (readList S b u i) := by
  cases b <;> exact ⟨rfl,rfl⟩

theorem read_complete (common : Common L r) (d : (L.rows j).dom t)
    (p : (L.rows j).cyclic = false) (b : Bool) :
    complete (path L) (L.rows j).d (readList (L.rows j) b t) := by
  cases b
  · exact complete_forward d p
  · exact reverse_complete (paired common) (complete_forward d p)

theorem select (common : Common L r) (active : ∃ t, (L.rows j).dom t)
    (p : (L.rows j).cyclic = false) :
    ∃ b, ∀ t, (L.rows j).dom t → chosen (L.rows j).d (readList (L.rows j) b t) := by
  obtain ⟨u,hu⟩ := active
  have either := choose_orientation (paired common)
    (fun x y e => arc_separate r x y (path_sub common e)) (complete_forward hu p)
  have choice : ∃ b, chosen (L.rows j).d (readList (L.rows j) b u) :=
    either.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨b,hb⟩ := choice
  exact ⟨b,fun t _ => (chosen_congr (fun i _ => read_copy _ b u t i)).mp hb⟩

end MISR.Integration.Destination.Native.Render
