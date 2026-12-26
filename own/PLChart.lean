module
public import LineCore

/-!
# Finite affine charts

PLOn is a finite interval cover by affine formulas with nonzero slope.
The formulas agree on overlaps since they describe a single function.
Intervals keep the actual endpoint ownership and may be singletons.
No continuity assumption is hidden in this definition. For the extended
return, the order isomorphism gives continuity in both directions.
-/
@[expose] public section
namespace MISR.Walk.Marked
open Overlay Lean.Grind

variable {X : Type} [Field X] [LE X]

def PLOn (D : X → Prop) (f : X → X) : Prop :=
  ∃ pieces : List (X → Prop),
    (∀ x, D x → ∃ P ∈ pieces, P x) ∧
    (∀ P ∈ pieces, ConvexI P ∧ (∀ x, P x → D x) ∧
      ∃ a b : X, a ≠ 0 ∧ ∀ x, P x → f x = a*x+b)

namespace PLOn

variable {D E : X → Prop} {f g : X → X}

theorem restrict (a : PLOn D f) (conv : ConvexI E) (sub : ∀ x, E x → D x) :
    PLOn E f := by
  obtain ⟨ps,cov,ok⟩ := a
  refine ⟨ps.map (fun p x => E x ∧ p x),?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,h⟩ := cov x (sub x hx)
    exact ⟨_, List.mem_map.mpr ⟨p,hp,rfl⟩,hx,h⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨cp,_,m,b,nz,eq⟩ := ok p hp
    refine ⟨?_,fun _ h => h.1,m,b,nz,fun x h => eq x h.2⟩
    intro x y z h k l r
    exact ⟨conv h.1 k.1 l r,cp h.2 k.2 l r⟩

theorem congr (a : PLOn D f) (eq : ∀ x, D x → f x = g x) : PLOn D g := by
  obtain ⟨ps,cov,ok⟩ := a
  refine ⟨ps,cov,?_⟩
  intro p hp
  obtain ⟨cp,sub,m,b,nz,e⟩ := ok p hp
  exact ⟨cp,sub,m,b,nz,fun x hx => (eq x (sub x hx)).symm.trans (e x hx)⟩

theorem union (a : PLOn D f) (b : PLOn E f) : PLOn (fun x => D x ∨ E x) f := by
  obtain ⟨ps,cp,ok⟩ := a
  obtain ⟨qs,cq,good⟩ := b
  refine ⟨ps ++ qs,?_,?_⟩
  · rintro x (h|h)
    · obtain ⟨p,hp,hx⟩ := cp x h
      exact ⟨p,List.mem_append.mpr (Or.inl hp),hx⟩
    · obtain ⟨p,hp,hx⟩ := cq x h
      exact ⟨p,List.mem_append.mpr (Or.inr hp),hx⟩
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · obtain ⟨c,s,e⟩ := ok p h
      exact ⟨c,fun x h => Or.inl (s x h),e⟩
    · obtain ⟨c,s,e⟩ := good p h
      exact ⟨c,fun x h => Or.inr (s x h),e⟩

theorem affine (d : ConvexI D) (a b : X) (nz : a ≠ 0) : PLOn D (fun x => a*x+b) := by
  refine ⟨[D],fun x h => ⟨D,by simp,h⟩,?_⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact ⟨d,fun _ h => h,a,b,nz,fun _ _ => rfl⟩

theorem translate (d : ConvexI D) (c : X) : PLOn D (fun x => x+c) := by
  exact (affine d 1 c (Ne.symm Field.zero_ne_one)).congr (by
    intro x _
    rw [Semiring.one_mul])

theorem comp (outer : PLOn E g) (inner : PLOn D f)
    (ord : Oriented D f) (into : ∀ x, D x → E (f x)) :
    PLOn D (fun x => g (f x)) := by
  obtain ⟨ps,cp,ok⟩ := inner
  obtain ⟨qs,cq,good⟩ := outer
  refine ⟨ps.flatMap (fun p => qs.map (fun q x => p x ∧ q (f x))),?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,a⟩ := cp x hx
    obtain ⟨q,hq,b⟩ := cq _ (into x hx)
    exact ⟨_,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,a,b⟩
  · intro t ht
    obtain ⟨p,hp,e⟩ := List.mem_flatMap.mp ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp e
    obtain ⟨pc,sub,a,b,ha,ep⟩ := ok p hp
    obtain ⟨qc,_,c,d,hc,eq⟩ := good q hq
    have po : Oriented p f := by
      rcases ord with h|h
      · left; exact fun {_ _} x y => h (sub _ x) (sub _ y)
      · right; exact fun {_ _} x y => h (sub _ x) (sub _ y)
    refine ⟨pull_interval pc qc po,fun x h => sub x h.1,c*a,c*b+d,?_,?_⟩
    · exact fun h => (Field.of_mul_eq_zero h).elim hc ha
    · intro x h
      change g (f x) = _
      rw [eq _ h.2,ep x h.1,Semiring.left_distrib,Semiring.mul_assoc,Semiring.add_assoc]

theorem inverse (a : PLOn D f) (conv : ConvexI E) (ord : Oriented E g)
    (into : ∀ x, E x → D (g x)) (right : ∀ x, E x → f (g x) = x) : PLOn E g := by
  obtain ⟨ps,cov,ok⟩ := a
  refine ⟨ps.map (fun p x => E x ∧ p (g x)),?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,h⟩ := cov _ (into x hx)
    exact ⟨_, List.mem_map.mpr ⟨p,hp,rfl⟩,hx,h⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    obtain ⟨cp,_,m,b,nz,eq⟩ := ok p hp
    refine ⟨pull_interval conv cp ord,fun _ h => h.1,m⁻¹,-(m⁻¹*b),
      fun h => nz (Field.inv_eq_zero_iff.mp h),?_⟩
    intro x h
    have e : x = m * g x + b := (right x h.1).symm.trans (eq _ h.2)
    calc
      g x = m⁻¹*(m*g x+b) + -(m⁻¹*b) := by
        rw [Semiring.left_distrib,← Semiring.mul_assoc,Field.inv_mul_cancel nz,
          Semiring.one_mul,Semiring.add_assoc,AddCommGroup.add_neg_cancel,Semiring.add_zero]
      _ = m⁻¹*x + -(m⁻¹*b) := by rw [← e]

/-- Compute the affine pieces of h by solving g(h(x))=f(x) on each
intersection of a piece of f with the preimage of a piece of g.
The nonzero slopes of g allow this even without a global inverse. -/
theorem solve {h : X → X} (a : PLOn D f) (b : PLOn E g)
    (ord : Oriented D h) (into : ∀ x, D x → E (h x))
    (equal : ∀ x, D x → g (h x) = f x) : PLOn D h := by
  obtain ⟨ps,cp,ok⟩ := a
  obtain ⟨qs,cq,good⟩ := b
  refine ⟨ps.flatMap (fun p => qs.map (fun q x => p x ∧ q (h x))),?_,?_⟩
  · intro x hx
    obtain ⟨p,hp,u⟩ := cp x hx
    obtain ⟨q,hq,v⟩ := cq _ (into x hx)
    exact ⟨_,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,u,v⟩
  · intro t ht
    obtain ⟨p,hp,e⟩ := List.mem_flatMap.mp ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp e
    obtain ⟨pc,sub,a,b,ha,ep⟩ := ok p hp
    obtain ⟨qc,_,c,d,hc,eq⟩ := good q hq
    have po : Oriented p h := by
      rcases ord with inc|dec
      · left; exact fun {_ _} x y => inc (sub _ x) (sub _ y)
      · right; exact fun {_ _} x y => dec (sub _ x) (sub _ y)
    refine ⟨pull_interval pc qc po,fun x u => sub x u.1,c⁻¹*a,c⁻¹*b + -(c⁻¹*d),?_,?_⟩
    · exact fun e => (Field.of_mul_eq_zero e).elim (fun w => hc (Field.inv_eq_zero_iff.mp w)) ha
    · intro x u
      have v : c * h x + d = a*x+b :=
        (eq _ u.2).symm.trans ((equal x (sub _ u.1)).trans (ep _ u.1))
      calc
        h x = c⁻¹*(c*h x+d) + -(c⁻¹*d) := by
          rw [Semiring.left_distrib,← Semiring.mul_assoc,Field.inv_mul_cancel hc,
            Semiring.one_mul,Semiring.add_assoc,AddCommGroup.add_neg_cancel,Semiring.add_zero]
        _ = c⁻¹*a*x + (c⁻¹*b + -(c⁻¹*d)) := by
          rw [v,Semiring.left_distrib,Semiring.mul_assoc,Semiring.add_assoc]

end PLOn

variable {P : Type} {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {H : Pending X m L} {s : Signature m N}
    {j : Fin m} [Std.IsLinearOrder X]

/-- The inverse address is the solution of the equation between a
pending level and its old row level at the given primitive coordinate. -/
theorem addr_pl (R : H.InternalAt s j) (full : H.FullLegs) (r : Bool)
    (leg : PLOn H.pair.dom (H.pair.level r))
    (row : let S := (L j.val).rows (s j r).1
           PLOn S.dom (S.level (S.lastRow (s j r).2))) :
    PLOn (H.imageAt s j r) (R.addr r) := by
  let S := (L j.val).rows (s j r).1
  have base : PLOn (H.imageAt s j r) (S.level (S.lastRow (s j r).2)) :=
    row.restrict (H.imageAt_convex full s j r)
      (fun x hx => ((H.imageAt_iff s j r x).mp hx).1)
  apply base.solve leg (R.addr_order r)
  · exact fun x hx => (R.addr_spec r hx).choose.1
  · rintro _ ⟨x,hx,rfl⟩
    rw [R.addr_of_coordinate r hx]
    exact (H.coordinate_spec j r x hx).2.symm

/-- The partial return is piecewise affine in either direction.
Leg and row charts may individually reverse their orders. -/
theorem rho_pl (R : H.InternalAt s j) (full : H.FullLegs)
    (legs : ∀ r, PLOn H.pair.dom (H.pair.level r))
    (rows : ∀ r, let S := (L j.val).rows (s j r).1
                 PLOn S.dom (S.level (S.lastRow (s j r).2))) (r : Bool) :
    PLOn (H.imageAt s j r) (R.rho r) := by
  have ord : Oriented (H.imageAt s j r) (R.rho r) := by
    have reflect {u v : X} (hu : H.imageAt s j r u) (hv : H.imageAt s j r v)
        (le : R.addr r u ≤ R.addr r v)
        (inc : ∀ a b (ha : H.cell s a) (hb : H.cell s b), a ≤ b →
          H.coordinate j (!r) a ha ≤ H.coordinate j (!r) b hb) :
        R.rho r u ≤ R.rho r v := by
      obtain ⟨x,hx,rfl⟩ := hu
      obtain ⟨y,hy,rfl⟩ := hv
      rw [R.addr_of_coordinate r hx,R.addr_of_coordinate r hy] at le
      rw [R.rho_coordinate r hx,R.rho_coordinate r hy]
      exact inc x y hx hy le
    have reflect_rev {u v : X} (hu : H.imageAt s j r u) (hv : H.imageAt s j r v)
        (le : R.addr r u ≤ R.addr r v)
        (dec : ∀ a b (ha : H.cell s a) (hb : H.cell s b), a ≤ b →
          H.coordinate j (!r) b hb ≤ H.coordinate j (!r) a ha) :
        R.rho r v ≤ R.rho r u := by
      obtain ⟨x,hx,rfl⟩ := hu
      obtain ⟨y,hy,rfl⟩ := hv
      rw [R.addr_of_coordinate r hx,R.addr_of_coordinate r hy] at le
      rw [R.rho_coordinate r hx,R.rho_coordinate r hy]
      exact dec x y hx hy le
    rcases R.addr_order r with up|down <;> rcases H.coordinate_order s j (!r) with inc|dec
    · left; exact fun {_ _} h k le => reflect h k (up h k le) inc
    · right; exact fun {_ _} h k le => reflect_rev h k (up h k le) dec
    · right; exact fun {_ _} h k le => reflect k h (down h k le) inc
    · left; exact fun {_ _} h k le => reflect_rev k h (down h k le) dec
  have composite := (legs (!r)).comp (addr_pl R full r (legs r) (rows r)) (R.addr_order r)
    (fun x hx => (R.addr_spec r hx).choose.1)
  apply composite.solve (rows (!r)) ord
  · intro x hx
    exact ((H.imageAt_iff s j (!r) _).mp (R.rho_image r hx)).1
  · rintro _ ⟨x,hx,rfl⟩
    rw [R.addr_of_coordinate r hx,R.rho_coordinate r hx]
    exact (H.coordinate_spec j (!r) x hx).2

end MISR.Walk.Marked
