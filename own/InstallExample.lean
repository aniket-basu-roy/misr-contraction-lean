module
public import InstallOwnership
public import InstallCarry
public import InstallInteriorGraph

/-! # A complete installation with two competing neighbors and two cycles

The center atom wins. Both maximizing versions tie at length zero.
The bridge between panels 1 and 2 occurs in version 1, while version 0
keeps both old rows as separate strips. The two independent interior
returns on panels 4 and 5 become cyclic only in version 1.
-/
@[expose] public section
namespace MISR.Walk.Overlay.PathExample.Install
open Plan Plan.Round Priority
open scoped Classical

abbrev A := Label (Fin 5) 2 6
abbrev Permits := Permissions (Fin 5) Nat (Fin 6) 2 6

def active : List A := (List.finRange 5).map fun i => (i,key i)

theorem active_iff (a : A) : a ∈ active ↔ a.2 ∈ (plan.pending a.1).atoms := by
  obtain ⟨i,s⟩ := a
  change (i,s) ∈ active ↔ s ∈ (pending i).atoms
  rw [active,List.mem_map,(pending i).mem_atoms]
  constructor
  · rintro ⟨j,_,e⟩
    cases e
    exact ⟨0,cell i⟩
  · rintro ⟨t,h⟩
    exact ⟨i,List.mem_finRange _,by rw [only_key i s h]⟩

theorem loop_at (i : Fin 5) (big : 3 ≤ i.val) (k : Fin 2) :
    (pending i).InternalAt (key i) k := by
  refine ⟨i.succ,0,false,false,true,0,0,rfl,rfl,cell i,cell i,?_,?_⟩ <;>
    simp [pending,pair,PairMap.tip,layers,row,Strip.tip,Strip.side,home,Nat.not_lt.mpr big]

noncomputable def order := center.atom :: table.atoms.erase center.atom

theorem listed : order ∈ orders table.atoms :=
  mem_orders.mpr (List.perm_cons_erase (table.all center.atom)).symm

noncomputable def rnd : plan.Round where
  D := table
  π := order
  active := active
  nd := (List.nodup_finRange 5).map _ (fun _ _ ne e => ne (congrArg Prod.fst e))
  mem := active_iff
  full := by
    rintro i r x y z ⟨u,d,rfl⟩ ⟨v,g,rfl⟩ xy yz
    have hu : u = 0 := d
    have hv : v = 0 := g
    subst u v
    exact ⟨0,rfl,Std.le_antisymm xy yz⟩
  omitIndex _ := 0
  convex := by
    rintro ⟨i,s⟩ r x y z hx hz xy yz
    obtain ⟨e,h,ex⟩ := (reserved i s r x).mp hx
    have ez := ((reserved i s r z).mp hz).2.2
    exact (reserved i s r y).mpr ⟨e,h,by omega⟩
  closes := by
    rintro ⟨i,s⟩ k _ r t h
    obtain ⟨rfl,big,rfl⟩ := (reserved i s r t).mp h
    refine ⟨0,(reserved i _ _ _).mpr ⟨rfl,big,rfl⟩,i.succ,0,r,rfl,rfl,?_,?_⟩ <;>
      cases r <;> simp [plan,pending,pair,PairMap.tip,layers,row,Strip.tip,Strip.side,home,
        Nat.not_lt.mpr big]
  shorter := by
    rintro ⟨i,s⟩ k no r t h
    obtain ⟨rfl,big,rfl⟩ := (reserved i s r t).mp h
    exact (no (loop_at i big k)).elim
  omitted := by
    rintro ⟨i,s⟩ r t h
    obtain ⟨rfl,big,rfl⟩ := (reserved i s r t).mp h
    exact ⟨loop_at i big 0,((pending i).best_iff (cell i) r 0).mpr (fun _ => Nat.le_refl _),
      fun _ _ => Nat.zero_le _⟩

theorem center_wins : Selected policy rnd.π center := by
  intro b hb
  have ne : center.atom ≠ b := fun e => no_self policy center (e.symm ▸ hb)
  change Before order center.atom b
  rw [Before,order,List.idxOf_cons_self,List.idxOf_cons]
  simp [beq_eq_false_iff_ne.mpr ne]

theorem first_live : ¬ Selected policy rnd.π first := by
  intro win
  exact center_wins.exclusive win (k:=1) (r:=false) (s:=true) (opposite_iff.mpr (left 1))

theorem last_live : ¬ Selected policy rnd.π last := by
  intro win
  exact center_wins.exclusive win (k:=1) (r:=true) (s:=false) (opposite_iff.mpr (right 1))

theorem free (p : plan.Point) (h : ¬ Selected policy rnd.π p) :
    rnd.D.key p ∈ rnd.losses ∧ ∀ r, rnd.next (p.tip r) = none := by
  have lose := (not_congr (rnd.D.selected policy rnd.π p)).mp h
  exact ⟨(rnd.mem_losses _).mpr ⟨rnd.D.listed p,lose⟩,
    rnd.lost_free (rnd.D.owns p) lose⟩

theorem neighbors :
    (rnd.D.key first ∈ rnd.losses ∧ ∀ r, rnd.next (first.tip r) = none) ∧
    (rnd.D.key last ∈ rnd.losses ∧ ∀ r, rnd.next (last.tip r) = none) :=
  ⟨free first first_live,free last last_live⟩

noncomputable def link : plan.Work := .inr (table.key center)

theorem perform : rnd.Perform 1 (table.key center) := by
  refine ⟨(rnd.D.selected policy rnd.π center).mp center_wins,?_⟩
  intro r
  change table.omitAt (table.key center) r ≠ 1
  rw [least_tied]
  decide

theorem whole (x : Nat) : rnd.region 1 link x ↔ x = 0 := by
  constructor
  · intro h
    exact h.1.1
  · rintro rfl
    exact ⟨table.owns center,perform⟩

theorem never (q : plan.Key) : ¬ rnd.Perform 0 q := by
  intro h
  let e : plan.Leg := (q.1,false)
  have lo := (e.winner_spec table.pos).2 0 rfl
  exact h.2 false (Fin.ext (Nat.eq_zero_of_le_zero lo))

theorem omitted (W : Permits) :
    link ∉ rnd.jobs 0 ∧
    ∀ i : Fin 6, i.val < 4 → ∃ j, (rnd.rebuilt 0 W).rows j = row i := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨x,hx⟩ := (rnd.job_iff 0 link).mp h
    exact never _ hx.2
  · intro i small
    have untouched : ∀ x, ¬ rnd.Removed 0 i x := by
      rintro x ⟨⟨a,s⟩|q,r,t,_,h,e,_⟩
      · obtain ⟨rfl,big,rfl⟩ := (reserved a s false t).mp h.1
        change home a r = i at e
        simp [home,Nat.not_lt.mpr big] at e
        subst i
        change a.val + 1 < 4 at small
        omega
      · exact never _ h.2
    obtain ⟨j,e,_⟩ := rnd.intact 0 W (a:=i) untouched ⟨0,rfl⟩
    exact ⟨j,e⟩

theorem installed (W : Permits) :
    link ∈ rnd.jobs 1 ∧ ∃ i, let T := (rnd.rebuilt 1 W).rows i
      (∀ x, T.dom x ↔ x = 0) ∧ T.cyclic = false ∧ T.d = 1 ∧
      flip (T.entry 0 0) = center.tip false ∧ T.entry 0 1 = center.tip true ∧
      rnd.next (center.tip false) = some (center.tip true) := by
  have h := (whole 0).mpr rfl
  have mem : Sum.inl link ∈ rnd.addresses 1 :=
    ((rnd.all_addresses 1).choose_spec.2.2.1 link).mpr ⟨0,h⟩
  obtain ⟨i,hi⟩ := List.get_of_mem mem
  refine ⟨(rnd.job_iff _ _).mpr ⟨0,h⟩,i,?_⟩
  have roweq : (rnd.rebuilt 1 W).rows i = (rnd.op 1 W link).parts.strip := by
    change (rnd.output 1 W i).parts.strip = _
    unfold output
    rw [hi]
    rfl
  rw [roweq]
  have bridge := (rnd.chart 1 link false).bridge (rnd.chart 1 link true)
    (rnd.region_convex 1 link) (endSlot 1 link false) (endSlot 1 link true) 0
  have cross := rnd.bridge 1 link rfl 0 h
  exact ⟨whole,rfl,rfl,bridge.1.trans (rnd.tip 1 link false h),
    bridge.2.trans (rnd.tip 1 link true h),
    by rw [rnd.tip 1 link false h,rnd.tip 1 link true h] at cross; exact cross.1⟩

theorem cycles (W : Permits) (a : Fin 5) (big : 3 ≤ a.val) (k : Fin 2) :
    ∃ i, (rnd.rebuilt k W).cyclicWords i = W k (a,key a) ∧
      let T := (rnd.rebuilt k W).rows i
      (∀ x, T.dom x ↔ x = 0) ∧ T.d = 0 ∧ (T.cyclic = true ↔ k = 1) := by
  have hk : (plan.pending a).InternalAt (key a) k := loop_at a big k
  obtain ⟨i,e,w⟩ := rnd.primitive_output k W (a:=(a,key a)) hk
    ⟨0,(reserved a _ _ _).mpr ⟨rfl,big,rfl⟩⟩
  refine ⟨i,w,?_⟩
  rw [e]
  refine ⟨fun x => ?_,rfl,?_⟩
  · rw [rnd.primitive_dom k (a:=(a,key a)) hk x]
    exact (reserved a _ _ _).trans (by simp [big])
  · rw [rnd.primitive_cyclic k (a:=(a,key a)) hk]
    change ((0 : Fin 2) ≠ k ↔ k = 1)
    omega

end MISR.Walk.Overlay.PathExample.Install
