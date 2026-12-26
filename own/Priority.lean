module
public import Std

/-! # Uniform priorities and the probability of a pointwise win

All counts are natural numbers. The sample space lists every permutation
of the supplied atom list exactly once. The probability statement is an
exact integer identity with positive denominator. No randomness or
independence between different pairs is assumed.
-/
@[expose] public section
namespace MISR.Walk.Priority
open scoped Classical
noncomputable section
variable {A : Type}

/-- A finite list containing all words of the specified length. -/
def words (atoms : List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => atoms.flatMap fun x => (words atoms n).map (x :: ·)

theorem words_cover (atoms p : List A) (h : ∀ x ∈ p, x ∈ atoms) :
    p ∈ words atoms p.length := by
  induction p with
  | nil => simp [words]
  | cons x xs ih =>
    rw [List.length_cons, words]
    exact List.mem_flatMap.mpr ⟨x,h _ (by simp),
      List.mem_map.mpr ⟨xs,ih (fun y hy => h y (by simp [hy])),rfl⟩⟩

theorem thin (l : List A) (P : A → Prop) :
    ∃ q : List A, q.Nodup ∧ ∀ a, a ∈ q ↔ a ∈ l ∧ P a := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨q,n,h⟩ := ih
    by_cases a : P x
    · by_cases b : x ∈ q
      · refine ⟨q,n,fun y => ?_⟩
        rw [List.mem_cons]
        exact ⟨fun hy => ⟨Or.inr ((h y).mp hy).1,((h y).mp hy).2⟩,
          by rintro ⟨rfl|hy,py⟩; exact b; exact (h y).mpr ⟨hy,py⟩⟩
      · refine ⟨x::q,List.nodup_cons.mpr ⟨b,n⟩,fun y => ?_⟩
        by_cases e : y = x <;> simp [e,h,a]
    · refine ⟨q,n,fun y => ?_⟩
      by_cases e : y = x <;> simp [e,h,a]

/-- All permutations, each represented by its list in decreasing priority. -/
def orders (atoms : List A) : List (List A) :=
  (thin (words atoms atoms.length) (fun p => p.Perm atoms)).choose

theorem orders_nodup (atoms : List A) : (orders atoms).Nodup :=
  (thin (words atoms atoms.length) (fun p => p.Perm atoms)).choose_spec.1

theorem mem_orders {atoms p : List A} : p ∈ orders atoms ↔ p.Perm atoms := by
  rw [orders,(thin _ _).choose_spec.2 p]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  rw [← h.length_eq]
  exact words_cover atoms p (fun _ hx => h.mem_iff.mp hx)

theorem positive (atoms : List A) : 0 < (orders atoms).length :=
  List.length_pos_of_mem (mem_orders.mpr (List.Perm.refl atoms))

def Before (p : List A) (a b : A) : Prop := p.idxOf a < p.idxOf b

def Wins (p : List A) (a : A) (rival : A → Prop) : Prop :=
  ∀ b, rival b → Before p a b

def winsCount (atoms : List A) (a : A) (rival : A → Prop) : Nat :=
  (orders atoms).countP fun p => decide (Wins p a rival)

theorem asymmetric {p : List A} {a b : A} : Before p a b → ¬ Before p b a :=
  fun h t => Nat.lt_asymm h t

theorem transitive {p : List A} {a b c : A} : Before p a b → Before p b c → Before p a c :=
  fun h k => Nat.lt_trans h k

theorem total {p : List A} {a b : A} (ha : a ∈ p) (hb : b ∈ p) (ne : a ≠ b) :
    Before p a b ∨ Before p b a := by
  have e : p.idxOf a ≠ p.idxOf b := by
    intro e
    apply ne
    have ax := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
    have bx := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
    rw [← ax,← bx]
    exact getElem_congr_idx e
  unfold Before
  omega

/-- Interchanging two atom labels acts by a bijection on the sample space. -/
def swap (a b x : A) := if x = a then b else if x = b then a else x

theorem swap_swap (a b x : A) : swap a b (swap a b x) = x := by
  by_cases h : x = a
  · subst x; simp [swap]
  · by_cases k : x = b
    · subst x; simp [swap,h]
    · simp [swap,h,k]

theorem swap_map (a b : A) (p : List A) :
    (p.map (swap a b)).map (swap a b) = p := by
  simp [List.map_map,Function.comp_def,swap_swap]

theorem nodup_of_left_inverse {f : A → A} (hf : ∀ x, f (f x) = x)
    {l : List A} (nd : l.Nodup) : (l.map f).Nodup :=
  List.Pairwise.map f (fun x y ne e =>
    ne ((hf x).symm.trans ((congrArg f e).trans (hf y)))) nd

theorem swap_perm (atoms : List A) (nd : atoms.Nodup) (all : ∀ x, x ∈ atoms)
    (a b : A) : ((orders atoms).map (fun p => p.map (swap a b))).Perm (orders atoms) := by
  have h {p : List A} (hp : p ∈ orders atoms) : p.map (swap a b) ∈ orders atoms := by
    have ps := mem_orders.mp hp
    apply mem_orders.mpr
    apply (List.perm_ext_iff_of_nodup
      (nodup_of_left_inverse (swap_swap a b) (ps.symm.nodup nd)) nd).mpr
    exact fun x => ⟨fun _ => all x, fun _ =>
      List.mem_map.mpr ⟨swap a b x,ps.mem_iff.mpr (all _),swap_swap a b x⟩⟩
  apply (List.perm_ext_iff_of_nodup
    (nodup_of_left_inverse (f:=fun p : List A => p.map (swap a b)) (swap_map a b)
      (orders_nodup atoms)) (orders_nodup atoms)).mpr
  intro p
  rw [List.mem_map]
  constructor
  · rintro ⟨q,hq,rfl⟩; exact h hq
  · exact fun hp => ⟨_,h hp,swap_map _ _ _⟩

theorem swap_index (p : List A) (a b x : A) :
    (p.map (swap a b)).idxOf (swap a b x) = p.idxOf x := by
  induction p with
  | nil => rfl
  | cons y ys ih =>
    have eq : swap a b y = swap a b x ↔ y = x :=
      ⟨fun e => (swap_swap a b y).symm.trans
        ((congrArg (swap a b) e).trans (swap_swap a b x)), congrArg _⟩
    have same : (swap a b y == swap a b x) = (y == x) :=
      Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using eq)
    simp [List.idxOf_cons,same,ih]

/-- Smallest index in a fixed candidate list containing the target. -/
def First (p D : List A) (a : A) : Prop :=
  ∀ b ∈ D, b ≠ a → Before p a b

theorem first_exists (p D : List A) (nonempty : D ≠ [])
    (all : ∀ x ∈ D, x ∈ p) : ∃ x ∈ D, First p D x := by
  induction D with
  | nil => contradiction
  | cons x xs ih =>
    by_cases zero : xs = []
    · subst xs
      exact ⟨x,by simp,by simp [First]⟩
    have rest := fun y (hy : y ∈ xs) => all y (List.mem_cons_of_mem x hy)
    obtain ⟨y,hy,h⟩ := ih zero rest
    by_cases e : x = y
    · subst x
      refine ⟨y,by simp,?_⟩
      intro z hz ne
      exact h z ((List.mem_cons.mp hz).resolve_left ne) ne
    rcases total (all x (by simp)) (rest y hy) e with a | b
    · refine ⟨x,by simp,?_⟩
      intro z hz ne
      by_cases k : z = y
      · exact k.symm ▸ a
      · exact transitive a (h z ((List.mem_cons.mp hz).resolve_left ne) k)
    · refine ⟨y,List.mem_cons_of_mem x hy,?_⟩
      intro z hz ne
      rcases List.mem_cons.mp hz with rfl | u
      · exact b
      · exact h z u ne

private theorem count_once {a : A} {D : List A} (nd : D.Nodup) (ha : a ∈ D) :
    D.count a = 1 := by
  induction D with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨hb,ht⟩ := List.nodup_cons.mp nd
    rw [List.count_cons]
    by_cases h : b = a
    · subst b
      have hz : bs.count a = 0 := Nat.eq_zero_of_not_pos (fun pos => hb (List.count_pos_iff.mp pos))
      simp [hz]
    · simp [h,ih ht ((List.mem_cons.mp ha).resolve_left (Ne.symm h))]

theorem first_count (p D : List A) (nd : D.Nodup) (nonempty : D ≠ [])
    (all : ∀ x ∈ D, x ∈ p) :
    (D.countP fun x => decide (First p D x)) = 1 := by
  obtain ⟨a,ha,h⟩ := first_exists p D nonempty all
  rw [← count_once nd ha,List.count_eq_countP]
  apply List.countP_congr
  intro x hx
  simp only [decide_eq_true_eq,beq_iff_eq]
  exact ⟨fun g => Classical.byContradiction fun ne => asymmetric (h x hx ne) (g a ha (Ne.symm ne)),
    fun e => e.symm ▸ h⟩

theorem swap_first {p D : List A} {a b : A} (hb : b ∈ D)
    (h : First p D a) : First (p.map (swap a b)) D b := by
  intro y hy ne
  let x := swap a b y
  have hx : x ∈ D := by unfold x swap; split; exact hb; exact hy
  have back : swap a b x = y := swap_swap a b y
  have f : swap a b a = b := by simp [swap]
  have e : x ≠ a := fun eq => ne (back.symm.trans ((congrArg (swap a b) eq).trans f))
  have k := h x hx e
  unfold Before at *
  rw [← swap_index p a b a,← swap_index p a b x,f,back] at k
  exact k

/-- Equiprobability by the same global label swap in every order. -/
theorem balanced (atoms : List A) (nd : atoms.Nodup) (all : ∀ x, x ∈ atoms)
    {D : List A} {a b : A} (ha : a ∈ D) (hb : b ∈ D) :
    ((orders atoms).countP fun p => decide (First p D a)) =
    ((orders atoms).countP fun p => decide (First p D b)) := by
  rw [← List.Perm.countP_eq (fun p => decide (First p D b)) (swap_perm atoms nd all a b),
    List.countP_map]
  apply List.countP_congr
  intro p _
  simp only [Function.comp_apply,decide_eq_true_eq]
  refine ⟨swap_first hb, fun k => ?_⟩
  have e : swap b a = swap a b := by
    funext x
    by_cases t : x = a
    · subst x; simp [swap]
    · by_cases u : x = b
      · subst x; simp [swap,t]
      · simp [swap,t,u]
  have q := swap_first ha k
  rw [e,swap_map] at q
  exact q

theorem add_row (D : List A) (f : A → Nat) (g : A → Bool) :
    (D.map (fun x => f x + if g x then 1 else 0)).sum =
      (D.map f).sum + D.countP g := by
  induction D with
  | nil => simp
  | cons a D ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,List.countP_cons]
    omega

theorem sum_constant (D : List A) (f : A → Nat) (k : Nat)
    (h : ∀ x ∈ D, f x = k) : (D.map f).sum = D.length * k := by
  induction D with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,h x (by simp),List.length_cons,Nat.succ_mul,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),Nat.add_comm]

theorem count_rows (ps : List (List A)) (D : List A) (nd : D.Nodup)
    (nonempty : D ≠ []) (all : ∀ p ∈ ps, ∀ x ∈ D, x ∈ p) :
    (D.map fun x => ps.countP fun p => decide (First p D x)).sum = ps.length := by
  induction ps with
  | nil => exact (sum_constant D _ 0 (fun _ _ => rfl)).trans (Nat.mul_zero _)
  | cons p ps ih =>
    have row := first_count p D nd nonempty (all p (by simp))
    have rest := ih (fun q hq => all q (List.mem_cons_of_mem _ hq))
    simp only [List.countP_cons]
    rw [add_row,rest,row,List.length_cons]

/-- Distinct competitor labels, irrespective of how many pairs give a conflict. -/
def rivals (atoms : List A) (rival : A → Prop) : List A :=
  atoms.filter fun x => decide (rival x)

theorem rival_mem {atoms : List A} (all : ∀ x, x ∈ atoms) {rival : A → Prop} {x : A} :
    x ∈ rivals atoms rival ↔ rival x := by simp [rivals,all x]

/-- For any number of competitors, the probability is exactly
one divided by one plus the number of competing atoms. -/
theorem exact_count (atoms : List A) (nd : atoms.Nodup) (all : ∀ x, x ∈ atoms)
    (a : A) (rival : A → Prop) (self : ¬rival a) :
    (orders atoms).length = ((rivals atoms rival).length + 1) * winsCount atoms a rival := by
  let D := a :: rivals atoms rival
  have ha : a ∈ D := by simp [D]
  have distinct : D.Nodup := List.nodup_cons.mpr
    ⟨fun h => self ((rival_mem all).mp h),nd.sublist List.filter_sublist⟩
  have to_win (p : List A) : First p D a ↔ Wins p a rival := by
    refine ⟨fun h b r => h b (List.mem_cons_of_mem _ ((rival_mem all).mpr r))
      (fun e => self (e ▸ r)),?_⟩
    exact fun h b hb ne => h b ((rival_mem all).mp ((List.mem_cons.mp hb).resolve_left ne))
  have rows := count_rows (orders atoms) D distinct (by simp [D])
    (fun _ hp x _ => (mem_orders.mp hp).mem_iff.mpr (all x))
  rw [← rows]
  apply sum_constant D _ (winsCount atoms a rival)
  intro x hx
  rw [balanced atoms nd all hx ha]
  exact List.countP_congr (by intro p _; simp only [decide_eq_true_eq,to_win])

theorem two_bound (atoms : List A) (nd : atoms.Nodup) (rival : A → Prop)
    (two : ∀ x y z, rival x → rival y → rival z → x = y ∨ x = z ∨ y = z) :
    (rivals atoms rival).length ≤ 2 := by
  have distinct : (rivals atoms rival).Nodup := nd.sublist List.filter_sublist
  have mem : ∀ x ∈ rivals atoms rival, rival x :=
    fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  generalize rivals atoms rival = l at *
  match l with
  | [] | [_] | [_,_] => simp
  | x :: y :: z :: zs =>
    obtain ⟨hx,h⟩ := List.nodup_cons.mp distinct
    have hy := (List.nodup_cons.mp h).1
    rcases two x y z (mem x (by simp)) (mem y (by simp)) (mem z (by simp)) with k|k|k
    · exact False.elim (hx (by simp [k]))
    · exact False.elim (hx (by simp [k]))
    · exact False.elim (hy (by simp [k]))

/-- The desired probability lower bound with a positive denominator. -/
theorem third (atoms : List A) (nd : atoms.Nodup) (all : ∀ x, x ∈ atoms)
    (a : A) (rival : A → Prop) (self : ¬rival a)
    (two : ∀ x y z, rival x → rival y → rival z → x = y ∨ x = z ∨ y = z) :
    0 < (orders atoms).length ∧ (orders atoms).length ≤ 3 * winsCount atoms a rival := by
  refine ⟨positive atoms,?_⟩
  rw [exact_count atoms nd all a rival self]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (two_bound atoms nd rival two))

end
end MISR.Walk.Priority
