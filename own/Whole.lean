module
public import Scan

/-!
# Selection of whole blocks of an interval partition

The partition covers the extended line. A block is kept only if all its
owned points lie in the given interval. Convexity and unique ownership
suffice for both the interior interval and the two incomplete blocks bound.
-/
@[expose] public section
namespace MISR.Walk.Marked

structure Partition (X K : Type) [LE X] where
  owns : K → X → Prop
  point : ∀ b, ∃ x, owns b x
  cover : ∀ x, ∃ b, owns b x
  unique : ∀ {b d x}, owns b x → owns d x → b = d
  convex : ∀ b, Overlay.ConvexI (owns b)

namespace Partition
variable {X K : Type} [LE X] (P : Partition X K)

def Keep (D : X → Prop) (b : K) := ∀ x, P.owns b x → D x

def U (D : X → Prop) (x : X) := ∃ b, P.Keep D b ∧ P.owns b x

def Incomplete (D : X → Prop) (b : K) :=
  (∃ x, P.owns b x ∧ D x) ∧ ¬ P.Keep D b

variable {D : X → Prop} {a b d : K} {x y z : X}

theorem U_subset (h : P.U D x) : D x := by
  obtain ⟨_,k,hx⟩ := h
  exact k x hx

theorem U_iff (h : P.owns b x) : P.U D x ↔ P.Keep D b := by
  constructor
  · rintro ⟨c,k,hc⟩
    exact P.unique hc h ▸ k
  · exact fun k => ⟨b,k,h⟩

/-- Each point of the interval outside U lies in an incomplete block. -/
theorem outside_iff (h : P.owns b x) (hx : D x) :
    ¬ P.U D x ↔ P.Incomplete D b := by
  rw [P.U_iff h]
  exact ⟨fun n => ⟨⟨x,h,hx⟩,n⟩,fun u => u.2⟩

variable [Std.IsLinearOrder X]

/-- A block strictly between two distinct owners cannot extend past either
witness, even when a witness is a singleton block. -/
theorem middle (h : Overlay.ConvexI D)
    (ha : P.owns a x) (hb : P.owns b y) (hd : P.owns d z)
    (hx : D x) (hz : D z) (xy : x ≤ y) (yz : y ≤ z)
    (ab : a ≠ b) (bd : b ≠ d) : P.Keep D b := by
  intro t ht
  have xt := (Std.le_total (a:=x) (b:=t)).resolve_right
    (fun tx => ab (P.unique ha (P.convex b ht hb tx xy)))
  have tz := (Std.le_total (a:=t) (b:=z)).resolve_right
    (fun zt => bd (P.unique (P.convex b hb ht yz zt) hd))
  exact h hx hz xt tz

theorem convex_U (h : Overlay.ConvexI D) : Overlay.ConvexI (P.U D) := by
  rintro x y z ⟨a,ka,ha⟩ ⟨d,kd,hd⟩ xy yz
  obtain ⟨b,hb⟩ := P.cover y
  refine (P.U_iff hb).mpr ?_
  by_cases ab : a = b
  · exact ab ▸ ka
  by_cases bd : b = d
  · exact bd.symm ▸ kd
  exact P.middle h ha hb hd (ka x ha) (kd z hd) xy yz ab bd

/-- The blocks meeting D without lying wholly in D have at most two
distinct owners. The proof works even if D is empty or a singleton. -/
theorem at_most_two (h : Overlay.ConvexI D) {a b d : K}
    (i : P.Incomplete D a) (j : P.Incomplete D b) (k : P.Incomplete D d) :
    a = b ∨ b = d ∨ a = d := by
  by_cases ab : a = b
  · exact Or.inl ab
  by_cases bd : b = d
  · exact Or.inr (Or.inl bd)
  by_cases ad : a = d
  · exact Or.inr (Or.inr ad)
  obtain ⟨⟨x,ha,hx⟩,na⟩ := i
  obtain ⟨⟨y,hb,hy⟩,nb⟩ := j
  obtain ⟨⟨z,hd,hz⟩,nd⟩ := k
  exfalso
  rcases Std.le_total (a:=x) (b:=y) with xy | yx
  · rcases Std.le_total (a:=y) (b:=z) with yz | zy
    · exact nb (P.middle h ha hb hd hx hz xy yz ab bd)
    rcases Std.le_total (a:=x) (b:=z) with xz | zx
    · exact nd (P.middle h ha hd hb hx hy xz zy ad (Ne.symm bd))
    · exact na (P.middle h hd ha hb hz hy zx xy (Ne.symm ad) ab)
  · rcases Std.le_total (a:=x) (b:=z) with xz | zx
    · exact na (P.middle h hb ha hd hy hz yx xz (Ne.symm ab) ad)
    rcases Std.le_total (a:=y) (b:=z) with yz | zy
    · exact nd (P.middle h hb hd ha hy hx yz zx bd (Ne.symm ad))
    · exact nb (P.middle h hd hb ha hz hx zy yx (Ne.symm bd) (Ne.symm ab))

end Partition
end MISR.Walk.Marked
