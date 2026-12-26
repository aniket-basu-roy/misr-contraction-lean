module
public import StaggerTests

/-! # A uniform break excludes two old returns

An interior switch in the target requires both old copies to arrive
together. Two returns enclose all switches of one old parameter fiber,
including its first and last rows, even when they coincide.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Cyclic
variable {X P : Type}

/-- Both copies transfer to opposite ports of one vertex. -/
def Joined (T : Copy P X → Option (Copy P X)) (z : Copy P X) :=
  ∃ y, T z = some y ∧ T (flip z) = some (flip y)

theorem Joined.flip_imp {T : Copy P X → Option (Copy P X)} {z : Copy P X}
    (j : Joined T z) : Joined T (flip z) := by
  obtain ⟨y,a,b⟩ := j
  exact ⟨flip y,b,by rw [flip_flip,flip_flip,a]⟩

theorem joined_flip (T : Copy P X → Option (Copy P X)) (z : Copy P X) :
    Joined T (flip z) ↔ Joined T z :=
  ⟨fun h => by simpa only [flip_flip] using h.flip_imp,Joined.flip_imp⟩

variable [LE X] (T : Copy P X → Option (Copy P X))

/-- The failed row may depend on the parameter. The failure can be a
missing copy or a split level with two distinct destination vertices. -/
def Broken (T : Copy P X → Option (Copy P X)) (S : Strip X P X) (V : X → Prop) :=
  ∀ t, V t → S.dom t → ∃ i, i ≤ S.d ∧ ¬ Joined T (S.entry t i)

variable {N : Nat} {mate : Copy P X → Option (Copy P X)}
    (L : Layer X P X N mate) (s : Fin N)

private theorem trace_remaining {t : X} (ht : (L.rows s).dom t) (r : Bool)
    (y : Word (Copy P X)) (z : Word (Copy P X))
    (f : Copy P X × Copy P X) (stop : ∃ u q, (L.rows s).dom u ∧ (L.rows s).tip q u = f.1)
    (x : Word (Copy P X)) (e : Copy P X × Copy P X) (i : Nat) (hi : i ≤ (L.rows s).d)
    (atRow : e.2 = (L.rows s).orientedEntry r t i)
    (sw : Switches flip (e :: (y ++ f :: z)))
    (join : ∀ a g h b, x ++ e :: (y ++ f :: z) = a ++ g :: h :: b → Joined T g.2)
    (prim : ∀ g ∈ y, L.Primitive g.1 g.2) :
    ∀ j, i ≤ j → j ≤ (L.rows s).d → Joined T ((L.rows s).orientedEntry r t j) := by
  induction y generalizing x e i with
  | nil =>
    have here := join x e f z rfl
    rw [atRow] at here
    have last : i = (L.rows s).d := by
      by_cases lt : i < (L.rows s).d
      · have edge : L.Primitive (flip ((L.rows s).orientedEntry r t i))
            ((L.rows s).orientedEntry r t (i+1)) :=
          ⟨s,t,ht,((L.rows s).orAdj_iff r t _ _).mp ⟨i,lt,.inl ⟨rfl,rfl⟩⟩⟩
        have eq : flip e.2 = f.1 := sw.1
        obtain ⟨u,q,hu,hq⟩ := stop
        rw [← atRow,eq,← hq] at edge
        exact False.elim (L.tip_excludes_primitive hu q _ edge)
      · omega
    intro j hj hj'
    rw [show j = i by omega]
    exact here
  | cons g y ih =>
    have here := join x e g (y ++ f :: z) rfl
    rw [atRow] at here
    have eq : flip e.2 = g.1 := sw.1
    have edge := prim g (by simp)
    rw [← eq,atRow] at edge
    have lt : i < (L.rows s).d := by
      by_cases last : i = (L.rows s).d
      · rw [last,Strip.orientedEntry_finish] at edge
        exact False.elim (L.tip_excludes_primitive ht (!r) _ edge)
      · omega
    have next : g.2 = (L.rows s).orientedEntry r t (i+1) :=
      Option.some.inj (edge.used.symm.trans
        ((L.rows s).orientedEntry_links r (L.links s) ht lt).1)
    have more := ih (x ++ [e]) g (i+1) lt next sw.2
      (by intro a u v b h; exact join a u v b (by simpa using h))
      (fun p hp => prim p (List.mem_cons_of_mem _ hp))
    intro j hj hj'
    by_cases q : j = i
    · rw [q]; exact here
    exact more j (by omega) hj'

/-- Starting and ending on terminal copies and using only primitive
edges in between forces all rows at the initial parameter to transfer
without loss or splitting. Direction is chosen by the starting port. -/
theorem full_fiber (x : Word (Copy P X)) (e : Copy P X × Copy P X)
    (y : Word (Copy P X)) (f : Copy P X × Copy P X) (z : Word (Copy P X))
    {t : X} (ht : (L.rows s).dom t) (r : Bool) (start : (L.rows s).tip r t = e.2)
    (stop : ∃ u q, (L.rows s).dom u ∧ (L.rows s).tip q u = f.1)
    (sw : Switches flip (x ++ e :: (y ++ f :: z)))
    (join : ∀ a g h b, x ++ e :: (y ++ f :: z) = a ++ g :: h :: b → Joined T g.2)
    (prim : ∀ g ∈ y, L.Primitive g.1 g.2) :
    ∀ i, i ≤ (L.rows s).d → Joined T ((L.rows s).entry t i) := by
  have all := trace_remaining T L s ht r y z f stop x e 0 (Nat.zero_le _)
    (by rw [Strip.orientedEntry_start,start]) (switches_drop x _ sw) join prim
  intro i hi
  cases r with
  | false => exact all i (Nat.zero_le _) hi
  | true =>
    have h := all ((L.rows s).d-i) (Nat.zero_le _) (Nat.sub_le _ _)
    rw [Strip.orientedEntry,ite_eq_left rfl,joined_flip,show (L.rows s).d-((L.rows s).d-i)=i by omega] at h
    exact h

/-- Every switched word in a uniformly broken portion of a cyclic strip
uses at most one return. Only actually traversed switches are tested. -/
theorem at_most_one (V : X → Prop) (F : Classifier (Copy P X))
    (cut : Broken T (L.rows s) V) {w : Word (Copy P X)}
    (sw : Switches flip w) (join : ∀ x e f y, w = x ++ e :: f :: y → Joined T e.2)
    (base : ∀ e ∈ w, F e = false → ∃ t, V t ∧ (L.rows s).dom t ∧ (L.rows s).Adj t e.1 e.2)
    (ret : ∀ e ∈ w, F e = true → ∀ z, z=e.1 ∨ z=e.2 →
      ∃ t r, V t ∧ (L.rows s).dom t ∧ (L.rows s).tip r t = z) : hits F w ≤ 1 := by
  apply one_return_of_uniform_break
  rintro x e y f z rfl he zero hf
  obtain ⟨t,r,vt,ht,start⟩ := ret e (by simp) he _ (.inr rfl)
  obtain ⟨u,q,_,hu,stop⟩ := ret f (by simp) hf _ (.inl rfl)
  obtain ⟨i,hi,bad⟩ := cut t vt ht
  apply bad
  apply full_fiber T L s x e y f z ht r start ⟨u,q,hu,stop⟩ sw join _ i hi
  intro g hg
  obtain ⟨v,_,hv,adj⟩ := base g (by simp [hg]) (Plan.Round.zero_at zero hg)
  exact ⟨s,v,hv,adj⟩

end MISR.Walk.Overlay.Cyclic

