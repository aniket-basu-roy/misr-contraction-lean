module
public import CyclicBook

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
open Opened
variable {X P : Type}

/-- Common copy map, injective wherever defined. Opposite incoming
ports have identical old vertices. No statement about absent copies. -/
structure Transfer (P X : Type) where
  send : Copy P X → Option (Copy P X)
  inj : PartialInjection send
  level : ∀ z v a b, send z = some a → send v = some b → a.1 = b.1 → z.1 = v.1

namespace Transfer
variable (T : Transfer P X)

theorem noMerge : NoMerge T.send flip flip := by
  intro z v a b p q e
  subst b
  have lv := T.level _ _ _ _ p q rfl
  have ne : z ≠ v := by
    intro same
    rw [same,q] at p
    have f := congrArg Prod.snd (Option.some.inj p)
    change (!a.2) = a.2 at f
    cases h : a.2 <;> simp [h] at f
  refine Prod.ext ?_ ?_
  · exact lv
  change (!z.2) = v.2
  have diff : z.2 ≠ v.2 := fun e => ne (Prod.ext lv e)
  cases a1 : z.2 <;> cases a2 : v.2 <;> simp_all

noncomputable def painted (F : Classifier (Copy P X)) :=
  (T.inj.exists_flagTransport F).choose

theorem paint (F : Classifier (Copy P X)) : FlagTransport T.send F (T.painted F) :=
  (T.inj.exists_flagTransport F).choose_spec

def image (E : Edge P X → Prop) (f : Edge P X) :=
  ∃ e, E e ∧ Sent T.send e f

/-- The destination graph language uses individual links and actual
switches. It asks for no source word or phase certificate. -/
def walk (E : Edge P X → Prop) (w : Word (Copy P X)) :=
  Switches flip w ∧ ∀ f ∈ w, T.image E f

theorem read_edges {E : Edge P X → Prop} {w : Word (Copy P X)}
    (h : ∀ f ∈ w, T.image E f) :
    ∃ u, Carries T.send u w ∧ ∀ e ∈ u, E e := by
  induction w with
  | nil => exact ⟨[],True.intro,by simp⟩
  | cons f w ih =>
    obtain ⟨e,g,p,q⟩ := h f (by simp)
    obtain ⟨u,c,hu⟩ := ih (fun d hd => h d (by simp [hd]))
    exact ⟨e::u,⟨p,q,c⟩,by simpa using And.intro g hu⟩

theorem interior {u w : Word (Copy P X)} (c : Carries T.send u w)
    (sw : Switches flip w) (x : Word (Copy P X)) (e f : Edge P X) (y : Word (Copy P X))
    (eq : u = x ++ e :: f :: y) : Joined T.send e.2 := by
  subst u
  obtain ⟨l,r,rfl,_,g⟩ := split_source c
  have sr := switches_drop l r sw
  cases r with
  | nil => contradiction
  | cons a r =>
    cases r with
    | nil => exact False.elim g.2.2
    | cons b r =>
      have link : flip a.2 = b.1 := sr.1
      have old := T.noMerge _ _ _ _ g.2.1 g.2.2.1 link
      exact ⟨a.2,g.2.1,by rw [old,link]; exact g.2.2.1⟩

theorem invert {E : Edge P X → Prop} {w : Word (Copy P X)} (h : T.walk E w) :
    ∃ u, Carries T.send u w ∧ Switches flip u ∧ (∀ e ∈ u, E e) ∧
      ∀ x e f y, u = x ++ e :: f :: y → Joined T.send e.2 := by
  obtain ⟨u,c,g⟩ := T.read_edges h.2
  exact ⟨u,c,c.switches T.noMerge h.1,g,T.interior c h.1⟩

end Transfer
variable [LE X] [LT X] {N m : Nat} {mate : Copy P X → Option (Copy P X)}
    {G : Layer X P X N mate} {s : Fin N} {i : Nat}

namespace Book
variable (D : Book m i (G.rows s)) (T : Transfer P X)
    {V : X → Prop} {w : Word (Copy P X)}

/-- No number of repetitions is imposed on the transferred graph. -/
theorem broken_count (b : Broken T.send (G.rows s) V) (h : T.walk (D.Arc V) w) :
    hits (T.painted D.F) w ≤ 1 := by
  obtain ⟨u,c,sw,arc,joined⟩ := T.invert h
  rw [← c.hits_eq (T.paint D.F)]
  apply at_most_one T.send G s V D.F b sw joined
  · intro e he cold
    rcases arc e he with base|⟨r,_⟩
    · exact base
    · exact False.elim (Bool.false_ne_true (cold.symm.trans (D.hot _ r)))
  · intro e he hot
    rcases arc e he with ⟨x,_,hx,hg⟩|⟨_,ret⟩
    · exact False.elim (Bool.false_ne_true ((D.cold e ⟨x,trivial,hx,hg⟩).symm.trans hot))
    · exact ret

theorem short_lift (ok : D.Native G s) (h : T.walk (D.Arc V) w)
    (len : hits (T.painted D.F) w ≤ 1) :
    ∃ u, Carries T.send u w ∧ G.offer u := by
  obtain ⟨u,c,sw,arc,_⟩ := T.invert h
  exact ⟨u,c,D.native_offer ok ⟨sw,fun e he => D.forget (arc e he),
    .inl (by rw [c.hits_eq (T.paint D.F)]; exact len)⟩⟩

theorem broken_lift (ok : D.Native G s) (b : Broken T.send (G.rows s) V)
    (h : T.walk (D.Arc V) w) : ∃ u, Carries T.send u w ∧ G.offer u :=
  D.short_lift T ok h (D.broken_count T b h)

theorem along_lift (ok : D.Native G s) (Q : Run D.system) (permit : Q.permits i)
    (h : Along T.send Q.path w) : ∃ u, Carries T.send u w ∧ G.offer u := by
  obtain ⟨u,sub,c⟩ := h.factor
  refine ⟨u,c,D.native_offer ok ⟨c.switches T.noMerge h.1,?_,.inr ⟨Q,permit,sub⟩⟩⟩
  intro e he
  obtain ⟨x,y,eq⟩ := sub
  exact D.motion Q permit _ (by rw [eq]; simp [he])

end Book

end MISR.Walk.Overlay.Cyclic

