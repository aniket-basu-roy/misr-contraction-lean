module
public import ImprovedInstallation
@[expose] public section

/-!
# The count of the initial overlay

Choose one parameter in every nonempty cell of each pending map. Charge
the first sample to that map. For each adjacent pair, choose a version
and leg on which its slots change, and charge the slot of the physically
higher end of the pair of samples. Taking the higher *physical* end is
essential when the leg is reversed. All witnesses are members of cells,
so this works for singletons and open ends alike.
-/

namespace MISR.Walk.Marked.Family
open Overlay Overlay.Plan Lean.Grind

namespace Boundary

variable {X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate}

section Samples
variable [Field X] (H : Pending X m L)

noncomputable def sample (s : Signature m N) : X := by
  classical
  exact if h : ∃ x, H.cell s x then h.choose else 0

theorem sample_ok {s : Signature m N} (live : s ∈ H.atoms) :
    H.cell s (sample H s) := by
  unfold sample
  rw [dif_pos ((H.mem_atoms s).mp live)]
  exact ((H.mem_atoms s).mp live).choose_spec

variable [LT X]

def First (s : Signature m N) :=
  ¬ ∃ t ∈ H.atoms, sample H t < sample H s

/-- u is the sample immediately before the current one. The slot l is
entered at the higher level, measured in physical coordinates. -/
def Jump (s : Signature m N) (j : Fin m) (r : Bool) (l : Slot N) :=
  let x := sample H s
  let f := H.pair.level r
  let visit := fun t => (L j.val).terminalAt l (H.pair.tip r t)
  ∃ u, H.pair.dom u ∧ u < x ∧
    (∀ t ∈ H.atoms, sample H t < x → sample H t ≤ u) ∧
    ((f u ≤ f x ∧ ¬visit u ∧ visit x) ∨
     (f x ≤ f u ∧ ¬visit x ∧ visit u))

end Samples

variable [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]

omit [LT X] [Std.LawfulOrderLT X] in
private theorem maximal {A : Type} (g : A → X) (p : A → Prop) (l : List A)
    (ok : ∃ a ∈ l, p a) : ∃ a ∈ l, p a ∧ ∀ b ∈ l, p b → g b ≤ g a := by
  induction l with
  | nil => obtain ⟨_,e,_⟩ := ok; contradiction
  | cons a l ih =>
    by_cases tail : ∃ b ∈ l, p b
    · obtain ⟨b,hb,pb,top⟩ := ih tail
      by_cases upd : p a ∧ g b ≤ g a
      · refine ⟨a,List.mem_cons_self,upd.1,?_⟩
        intro z hz pz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact Std.le_refl _
        · exact Std.le_trans (top _ hz pz) upd.2
      · refine ⟨b,List.mem_cons_of_mem _ hb,pb,?_⟩
        intro z hz pz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact (Std.le_total : g _ ≤ g b ∨ g b ≤ g _).resolve_right (fun e => upd ⟨pz,e⟩)
        · exact top _ hz pz
    · have eq : ∀ z ∈ a :: l, p z → z = a :=
        fun z hz pz => (List.mem_cons.mp hz).resolve_right (fun h => tail ⟨z,h,pz⟩)
      obtain ⟨x,hx,px⟩ := ok
      refine ⟨a,List.mem_cons_self,(eq x hx px) ▸ px,?_⟩
      intro z hz pz
      rw [eq z hz pz]
      exact Std.le_refl _

variable [Field X] {H : Pending X m L} {s t : Signature m N} {j : Fin m}
    {r : Bool} {l : Slot N}

theorem first_unique (hs : s ∈ H.atoms) (ht : t ∈ H.atoms)
    (a : First H s) (b : First H t) : s = t := by
  rcases Std.lt_trichotomy (sample H s) (sample H t) with lt|eq|gt
  · exact False.elim (b ⟨s,hs,lt⟩)
  · exact H.cell_unique (sample_ok H hs) (eq.symm ▸ sample_ok H ht)
  · exact False.elim (a ⟨t,ht,gt⟩)

theorem jump_exists (hs : s ∈ H.atoms) (h : ¬First H s) :
    ∃ j r l, Jump H s j r l := by
  obtain ⟨u,hu,lt,prev⟩ := maximal (sample H) (fun u => sample H u < sample H s)
    H.atoms (Classical.byContradiction h)
  have diff : ∃ j r, u j r ≠ s j r := by
    apply Classical.byContradiction
    intro bad
    have e : u = s := by
      funext j r
      exact Classical.byContradiction fun n => bad ⟨j,r,n⟩
    rw [e] at lt
    exact (Std.lt_irrefl lt).elim
  obtain ⟨j,r,ne⟩ := diff
  have a := sample_ok H hu
  have b := sample_ok H hs
  rcases (Std.le_total : H.pair.level r (sample H u) ≤ H.pair.level r (sample H s) ∨
      H.pair.level r (sample H s) ≤ H.pair.level r (sample H u)) with up|dn
  · exact ⟨j,r,s j r,_,a.1,lt,prev,Or.inl ⟨up,
      fun v => ne ((L j.val).terminal_unique (a.2 j r) v),b.2 j r⟩⟩
  · exact ⟨j,r,u j r,_,a.1,lt,prev,Or.inr ⟨dn,
      fun v => ne ((L j.val).terminal_unique v (b.2 j r)),a.2 j r⟩⟩

omit [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
theorem high_low (hs : s ∈ H.atoms) (a : Jump H s j r l) :
    ∃ u v, H.pair.dom u ∧ H.pair.dom v ∧ H.pair.level r u ≤ H.pair.level r v ∧
      ¬(L j.val).terminalAt l (H.pair.tip r u) ∧
      (L j.val).terminalAt l (H.pair.tip r v) := by
  obtain ⟨u,du,_,_,d⟩ := a
  have dx := (sample_ok H hs).1
  exact d.elim (fun e => ⟨_,_,du,dx,e⟩) (fun e => ⟨_,_,dx,du,e⟩)

private theorem no_later (hs : s ∈ H.atoms) (ht : t ∈ H.atoms)
    (a : Jump H s j r l) (b : Jump H t j r l) :
    ¬ sample H s < sample H t := by
  intro lt
  obtain ⟨u,du,ux,_,a⟩ := a
  obtain ⟨v,dv,vy,prev,b⟩ := b
  have dx := (sample_ok H hs).1
  have dy := (sample_ok H ht).1
  have xv := prev s hs lt
  have ux' := Std.le_of_lt ux
  have vy' := Std.le_of_lt vy
  have cv := H.piece_convex j r l
  rcases a with ⟨ax,outU,inX⟩|⟨au,outX,inU⟩ <;>
    rcases b with ⟨by',outV,inY⟩|⟨bv,outY,inV⟩
  · exact outV (cv ⟨dx,inX⟩ ⟨dy,inY⟩ xv vy').2
  · rcases H.pair.order r with inc|dec
    · have eq := H.pair.inject r _ _ dv dy (Std.le_antisymm (inc dv dy vy') bv)
      exact outY (eq ▸ inV)
    · have eq := H.pair.inject r _ _ du dx (Std.le_antisymm ax (dec du dx ux'))
      exact outU (eq.symm ▸ inX)
  · exact outX (cv ⟨du,inU⟩ ⟨dy,inY⟩ ux' (Std.le_of_lt lt)).2
  · exact outX (cv ⟨du,inU⟩ ⟨dv,inV⟩ ux' xv).2

theorem jump_unique (hs : s ∈ H.atoms) (ht : t ∈ H.atoms)
    (a : Jump H s j r l) (b : Jump H t j r l) : s = t := by
  rcases Std.lt_trichotomy (sample H s) (sample H t) with lt|eq|gt
  · exact (no_later hs ht a b lt).elim
  · exact H.cell_unique (sample_ok H hs) (eq.symm ▸ sample_ok H ht)
  · exact (no_later ht hs b a gt).elim


omit [Field X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
private theorem same_track {a b : Copy P X}
    (aa : (L j.val).terminalAt l a) (bb : (L j.val).terminalAt l b) :
    a.1.1 = b.1.1 ∧ a.2 = b.2 := by
  obtain ⟨_,x,_,rfl⟩ := aa
  obtain ⟨_,y,_,rfl⟩ := bb
  exact ⟨rfl,rfl⟩

omit [Field X] [LT X] [Std.LawfulOrderLT X] in
/-- If the high point of one transition lies under the high point of a
second transition charging the same slot, it is in the image of the
second leg. Otherwise its slot contains the second low point too. -/
private theorem overlap {a : Copy P X} {G : Pending X m L}
    (full : G.FullLegs) {u v : X} (du : G.pair.dom u) (dv : G.pair.dom v)
    (uv : G.pair.level r u ≤ G.pair.level r v)
    (aa : (L j.val).terminalAt l a)
    (low : ¬(L j.val).terminalAt l (G.pair.tip r u))
    (high : (L j.val).terminalAt l (G.pair.tip r v))
    (le : a.1.2 ≤ G.pair.level r v) :
    ∃ t, G.pair.dom t ∧ a = G.pair.tip r t := by
  obtain ⟨ha,pa⟩ := same_track aa high
  change a.1.1 = G.pair.panel r at ha
  change a.2 = G.pair.port r at pa
  have lower : G.pair.level r u ≤ a.1.2 := by
    apply Classical.byContradiction
    intro neg
    have cl := ((L j.val).rows l.1).track_convex l.2 (G.pair.panel r) (G.pair.port r)
    have ea : a = ((G.pair.panel r,a.1.2),G.pair.port r) := Prod.ext (Prod.ext ha rfl) pa
    have own : ((L j.val).rows l.1).owns l.2
        ((G.pair.panel r,a.1.2),G.pair.port r) := ea ▸ aa.2
    have al := (Std.le_total : a.1.2 ≤ G.pair.level r u ∨ G.pair.level r u ≤ a.1.2).resolve_right neg
    exact low ⟨high.1,cl own high.2 al uv⟩
  obtain ⟨t,dt,et⟩ := full r ⟨u,du,rfl⟩ ⟨v,dv,rfl⟩ lower le
  exact ⟨t,dt,Prod.ext (Prod.ext ha et.symm) pa⟩

variable {J : Type} (F : Family J X m L)

omit [Std.LawfulOrderLT X] in
theorem slot_unique (full : ∀ i, (F.pending i).FullLegs)
    {i i' : J} {r' : Bool} (hs : s ∈ (F.pending i).atoms)
    (ht : t ∈ (F.pending i').atoms)
    (a : Jump (F.pending i) s j r l) (b : Jump (F.pending i') t j r' l) :
    i = i' ∧ r = r' := by
  obtain ⟨u,v,du,dv,uv,low,high⟩ := high_low hs a
  obtain ⟨w,z,dw,dz,wz,low',high'⟩ := high_low ht b
  rcases (Std.le_total : (F.pending i).pair.level r v ≤ (F.pending i').pair.level r' z ∨
      (F.pending i').pair.level r' z ≤ (F.pending i).pair.level r v) with vz|zv
  · obtain ⟨y,dy,eq⟩ := overlap (full i') dw dz wz high low' high' vz
    exact F.matching i i' r r' v y dv dy eq
  · obtain ⟨y,dy,eq⟩ := overlap (full i) du dv uv high' low high zv
    exact F.matching i i' r r' y z dy dz eq.symm


abbrev Ticket (J : Type) (m N : Nat) := Sum J (Fin m × Slot N)

def Issued (a : Label J m N) : Ticket J m N → Prop
  | .inl i => a.1 = i ∧ First (F.pending a.1) a.2
  | .inr (v,l) => ∃ r, Jump (F.pending a.1) a.2 v r l

theorem issue {a : Label J m N} (h : a ∈ F.initial) :
    ∃ t, Issued F a t := by
  by_cases first : First (F.pending a.1) a.2
  · exact ⟨.inl a.1,rfl,first⟩
  · obtain ⟨v,r,l,e⟩ := jump_exists ((F.active_list.choose_spec.2.1 a).mp h) first
    exact ⟨.inr (v,l),r,e⟩

theorem distinct (full : ∀ i, (F.pending i).FullLegs)
    {a b : Label J m N} {u : Ticket J m N}
    (ha : a ∈ F.initial) (hb : b ∈ F.initial)
    (aa : Issued F a u) (bb : Issued F b u) : a = b := by
  have sa := (F.active_list.choose_spec.2.1 _).mp ha
  have sb := (F.active_list.choose_spec.2.1 _).mp hb
  obtain ⟨i,s⟩ := a
  obtain ⟨d,t⟩ := b
  change s ∈ (F.pending i).atoms at sa
  change t ∈ (F.pending d).atoms at sb
  cases u with
  | inl w =>
    obtain ⟨e,fa⟩ := aa
    obtain ⟨f,fb⟩ := bb
    change i = w at e
    change d = w at f
    subst i d
    exact Prod.ext rfl (first_unique sa sb fa fb)
  | inr w =>
    obtain ⟨j,l⟩ := w
    obtain ⟨r,ja⟩ := aa
    obtain ⟨v,jb⟩ := bb
    obtain ⟨rfl,rfl⟩ := slot_unique F full sa sb ja jb
    exact Prod.ext rfl (jump_unique sa sb ja jb)

noncomputable def old (L : Nat → Layer X P X N mate) (j : Fin m) :
    List (Fin m × Slot N) :=
  (liveIndices (fun i => ((L j.val).rows i).dom)).flatMap
    fun i => [(j,i,false),(j,i,true)]

omit [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] [Field X] in
theorem old_length (L : Nat → Layer X P X N mate) (j : Fin m) :
    (old L j).length = 2 * Plan.Round.size (L j.val) := by
  unfold old Plan.Round.size liveCount
  generalize liveIndices _ = u
  induction u with
  | nil => rfl
  | cons i u ih =>
    simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,List.length_nil]
    omega

omit [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] [Field X] in
theorem old_sum (L : Nat → Layer X P X N mate) (v : List (Fin m)) :
    (v.flatMap (old L)).length = 2 * (v.map (fun j => Plan.Round.size (L j.val))).sum := by
  induction v with
  | nil => rfl
  | cons j v ih =>
    rw [List.flatMap_cons,List.length_append,old_length,ih,List.map_cons,List.sum_cons,Nat.mul_add]

noncomputable def tickets : List (Ticket J m N) :=
  F.ids.map Sum.inl ++ ((List.finRange m).flatMap (old L)).map Sum.inr

omit [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
theorem tickets_length :
    (tickets F).length = F.ids.length + 2*Plan.Round.total m L := by
  rw [tickets,List.length_append,List.length_map,List.length_map,old_sum]
  rfl

omit [Std.IsLinearOrder X] [Std.LawfulOrderLT X] in
theorem valid {a : Label J m N} {u : Ticket J m N} (ha : a ∈ F.initial)
    (aa : Issued F a u) : u ∈ tickets F := by
  apply List.mem_append.mpr
  cases u with
  | inl i => exact Or.inl (List.mem_map.mpr ⟨i,F.all i,rfl⟩)
  | inr w =>
    obtain ⟨j,l⟩ := w
    obtain ⟨r,e⟩ := aa
    obtain ⟨_,_,_,_,_,_,_,x,hx,_⟩ :=
      high_low ((F.active_list.choose_spec.2.1 _).mp ha) e
    refine Or.inr (List.mem_map.mpr ⟨(j,l),List.mem_flatMap.mpr
      ⟨j,List.mem_finRange j,List.mem_flatMap.mpr ⟨l.1,(mem_liveIndices _ _).mpr ⟨x,hx⟩,?_⟩⟩,rfl⟩)
    obtain ⟨i,b⟩ := l
    cases b <;> simp

end Boundary

open Boundary
variable {X J P : Type} [LE X] [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    [Field X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} (F : Family J X m L)

/-- The common refinement uses at most one ticket per pending map
and one per live strip end in each version. -/
theorem overlay_count (full : ∀ i, (F.pending i).FullLegs) :
    F.initial.length ≤ F.ids.length + 2*Plan.Round.total m L := by
  classical
  let tag : Label J m N → Ticket J m N := fun a =>
    if h : a ∈ F.initial then (issue F h).choose else .inl a.1
  have hit {a : Label J m N} (h : a ∈ F.initial) : Issued F a (tag a) := by
    unfold tag
    rw [dif_pos h]
    exact (issue F h).choose_spec
  have nd : (F.initial.map tag).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem
      (fun ha hb ne e => ne (distinct F full ha hb (hit ha) (e.symm ▸ hit hb)))
      F.active_list.choose_spec.1)
  have sub : F.initial.map tag ⊆ tickets F := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    exact valid F ha (hit ha)
  have result := nd.length_le_of_subset sub
  rw [List.length_map,tickets_length] at result
  exact result

variable [OrderedRing X]

/-- All numerical fields follow from an installation of the actual family. -/
noncomputable def installed_counts
    (c : Complete X) (res : Fin m) (full : ∀ i, (F.pending i).FullLegs)
    (D : DecisionData (F.plan c res)) (π : List (F.plan c res).Atom)
    (W : Plan.Round.Permissions J X P m N) {M : Nat}
    {out : Nat → Layer X P X M (F.round c res full D π).next}
    (installed : (F.round c res full D π).Installed W out) :
    MISR.Integration.Counts m (Plan.Round.total m L) F.ids.length
      (Plan.Round.total m out) (F.round c res full D π).losses.length :=
  F.counts_of_install c res full D π W installed (F.overlay_count full)

end MISR.Walk.Marked.Family
