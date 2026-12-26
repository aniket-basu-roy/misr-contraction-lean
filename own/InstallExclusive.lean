module
public import InstallWork

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B)

variable [Std.IsLinearOrder X] (k : Fin m)
    {a b : Label J m N} {r s : Bool} {t x : X} {q d : B.Key}

def Uses (w : B.Work) (r : Bool) := r = false ∨ two k w = true

theorem in_reserved (h : R.region k (.inl a) t)
    (u : Uses (B:=B) k (.inl a) r) : (B.batch a).reserve r t := by
  rcases u with rfl|u
  · exact h.1
  · cases r
    · exact h.1
    · exact h.2 u

theorem reserve_port (h : R.region k (.inl a) t)
    (u : Uses (B:=B) k (.inl a) r) :
    B.Reserved a (port (B:=B) (.inl a) r t) := ⟨r,t,R.in_reserved k h u,rfl⟩

theorem unique_interior (h : R.region k (.inl a) t) (g : R.region k (.inl b) x)
    (u : Uses (B:=B) k (.inl a) r) (v : Uses (B:=B) k (.inl b) s)
    (e : (L k.val).Together (port (B:=B) (.inl a) r t) (port (B:=B) (.inl b) s x)) :
    a = b ∧ r = s ∧ t = x := by
  have ra := R.reserve_port k h u
  have rb := R.reserve_port k g v
  have ab : a = b := Support.owner (k:=k) ⟨_,ra,e⟩ rb
  subst b
  have f := R.own k h r
  have l := R.own k g s
  rcases (Layer.Together.iff_ends f l).mp e with e|e
  · exact B.identify (a:=a) (b:=a) (R.sub k _ _ h) (R.sub k _ _ g) e
  by_cases d : two (B:=B) k (.inl a) = true
  · exact (R.shorter a k ((double_iff k a).mp d) r t (R.in_reserved k h u) _ e rb.free).elim
  obtain rfl := u.resolve_right d
  obtain rfl := v.resolve_right d
  obtain ⟨i,y,c,hp,hy,left,right⟩ := e
  have p := (L k.val).terminal_unique (l:=(i,c)) ⟨hp,y,hy,left⟩ f
  have p' := (L k.val).terminal_unique (l:=(i,!c)) ⟨hp,y,hy,right⟩ l
  have bad : c = !c := congrArg Prod.snd (p.trans p'.symm)
  cases c <;> contradiction

theorem separate_interior (h : R.region k (.inl a) t)
    (u : Uses (B:=B) k (.inl a) r) (g : R.region k (.inr q) x) :
    ¬ (L k.val).Together (port (B:=B) (.inl a) r t) (port (B:=B) (.inr q) s x) := by
  intro e
  let p : B.Point := ⟨q.1,x,g.1.1⟩
  have eq : p.tip s = port (B:=B) (.inr q) s x := (p.origin.2 s).1
  rw [← eq] at e
  exact p.unaffected s k a ⟨_,R.reserve_port k h u,e⟩

theorem unique_decision (h : R.region k (.inr q) t) (g : R.region k (.inr d) x)
    (e : (L k.val).Together (port (B:=B) (.inr q) r t) (port (B:=B) (.inr d) s x)) :
    q = d ∧ r = s ∧ t = x := by
  let W : Policy J X m N := fun _ _ _ => False
  let p : B.Point := ⟨q.1,t,h.1.1⟩
  let f : B.Point := ⟨d.1,x,g.1.1⟩
  have qp : R.D.key p = q := R.D.unique p rfl h.1
  have df : R.D.key f = d := R.D.unique f rfl g.1
  have win : Selected W R.π p := (R.D.selected W R.π p).mpr (qp.symm ▸ h.2.1)
  have won : Selected W R.π f := (R.D.selected W R.π f).mpr (df.symm ▸ g.2.1)
  have pp : p.tip r = port (B:=B) (.inr q) r t := (p.origin.2 r).1
  have ff : f.tip s = port (B:=B) (.inr d) s x := (f.origin.2 s).1
  rw [← pp,← ff] at e
  have eq := win.path_unique won (r:=r) (s:=s) (k:=k) (.old e)
  exact ⟨qp.symm.trans ((congrArg R.D.key eq.1).trans df),eq.2,congrArg Point.t eq.1⟩

/-- The same underlying strip can occur twice, but never at the same
old parameter. Even two sides of the same operation are distinguished. -/
theorem unique_job {w b : B.Work} (h : R.region k w t) (g : R.region k b x)
    (u : Uses k w r) (v : Uses k b s)
    (hi : idx k w r = idx k b s) (hu : coord k w r t = coord k b s x) :
    w = b ∧ r = s ∧ t = x := by
  have e := R.together k h g hi hu
  cases w with
  | inl a =>
    cases b with
    | inl c =>
      have z := R.unique_interior k h g u v e
      exact ⟨congrArg Sum.inl z.1,z.2⟩
    | inr c => exact (R.separate_interior k h u g e).elim
  | inr a =>
    cases b with
    | inl c => exact (R.separate_interior k g v h e.symm).elim
    | inr c =>
      have z := R.unique_decision k h g e
      exact ⟨congrArg Sum.inr z.1,z.2⟩

end MISR.Walk.Overlay.Plan.Round

