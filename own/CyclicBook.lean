module
public import CyclicBreak
public import CyclicPath

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}
variable [LE X] [LT X] {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {G : Layer X P X N mate} {s : Fin N} {i : Nat}

abbrev Edge (P X : Type) := Copy P X × Copy P X

def EndIn (S : Strip X P X) (V : X → Prop) (z : Copy P X) :=
  ∃ t r, V t ∧ S.dom t ∧ S.tip r t = z

def OnList (S : Strip X P X) (V : X → Prop) (z : Copy P X) :=
  ∃ t j, V t ∧ j ≤ S.d ∧ S.dom t ∧ (S.entry t j).1 = z.1

def InRow (S : Strip X P X) (V : X → Prop) (e : Edge P X) :=
  ∃ t, V t ∧ S.dom t ∧ S.Adj t e.1 e.2

/-- Source geometry. The type of moving blocks can be empty. -/
structure Book (m i : Nat) (S : Strip X P X) where
  K : Type
  A : Offers (Copy P X)
  M : Matching (Copy P X)
  F : Classifier (Copy P X)
  opposite : M.opp = flip
  system : System X (Copy P X) K m A M F
  turn : Edge P X → Prop
  unturn : ∀ e, turn e → turn e.swap
  fswap : ∀ e, F e.swap = F e
  ends : ∀ e, turn e → ∀ z, z = e.1 ∨ z = e.2 → EndIn S (fun _ => True) z
  cold : ∀ e, InRow S (fun _ => True) e → F e = false
  hot : ∀ e, turn e → F e = true
  motion : ∀ Q : Run system, Q.permits i →
    ∀ e ∈ Q.path, InRow S (fun _ => True) e ∨ turn e

namespace Book
variable {S : Strip X P X} (D : Book m i S)

def Arc (V : X → Prop) (e : Edge P X) :=
  InRow S V e ∨ D.turn e ∧ ∀ z, z = e.1 ∨ z = e.2 → EndIn S V z

def legal (w : Word (Copy P X)) :=
  Switches flip w ∧ (∀ e ∈ w, InRow S (fun _ => True) e ∨ D.turn e) ∧
    (hits D.F w ≤ 1 ∨ D.system.offers i w)

def Native (G : Layer X P X N mate) (s : Fin N) (D : Book m i (G.rows s)) :=
  (G.rows s).cyclic = true ∧ ∀ w : Word (Copy P X),
    (∀ e ∈ w, G.touches s e.1 ∧ G.touches s e.2) → (G.cyclicWords s w ↔ D.legal w)

theorem rows {e : Edge P X} {V : X → Prop} (he : D.Arc V e) :
    ∀ z, z = e.1 ∨ z = e.2 → OnList S V z := by
  intro z hz
  rcases he with ⟨t,v,h,j,lt,p⟩|⟨_,ret⟩
  · rcases p with ⟨p,q⟩|⟨p,q⟩ <;> rcases hz with rfl|rfl
    · exact ⟨t,j,v,Nat.le_of_lt lt,h,by rw [p]; rfl⟩
    · exact ⟨t,j+1,v,lt,h,by rw [q]⟩
    · exact ⟨t,j+1,v,lt,h,by rw [p]⟩
    · exact ⟨t,j,v,Nat.le_of_lt lt,h,by rw [q]; rfl⟩
  · obtain ⟨t,r,v,h,rfl⟩ := ret z hz
    exact ⟨t,_,v,S.last_le r,h,rfl⟩

theorem forget {e : Edge P X} {V : X → Prop} (he : D.Arc V e) :
    InRow S (fun _ => True) e ∨ D.turn e := by
  rcases he with ⟨t,_,d,a⟩|⟨r,_⟩
  · exact .inl ⟨t,trivial,d,a⟩
  · exact .inr r

theorem all_arc {e : Edge P X} (h : InRow S (fun _ => True) e ∨ D.turn e) :
    D.Arc (fun _ => True) e :=
  h.imp_right fun t => ⟨t,D.ends _ t⟩

theorem native_offer (D : Book m i (G.rows s)) (ok : D.Native G s)
    {w : Word (Copy P X)} (h : D.legal w) : G.offer w := by
  have touch : ∀ e ∈ w, G.touches s e.1 ∧ G.touches s e.2 := by
    intro e he
    have row := D.rows (D.all_arc (h.2.1 e he))
    have both : ∀ z, z = e.1 ∨ z = e.2 → G.touches s z := by
      intro z hz
      obtain ⟨t,j,_,le,d,p⟩ := row z hz
      exact ⟨j,t,le,d,p⟩
    exact ⟨both _ (.inl rfl),both _ (.inr rfl)⟩
  exact .inr (.inr ⟨s,ok.1,.inl ((ok.2 w touch).mpr h),touch⟩)

end Book

end MISR.Walk.Overlay.Cyclic

