module
public import EndFiber
public import EndMap

@[expose] public section
namespace MISR.Walk.Overlay.Cyclic.EndFiber
variable {P X : Type} [LE X]

/-- Realize an interval bijection of physical levels as a single row. -/
def asRow (f : ReturnMap X) (p : P) (b : Bool) : Strip X P X where
  dom := f.dom
  convex := f.convex
  d := 0
  panel _ := p
  level _ := f.rho
  port _ := b
  oriented _ _ := f.orient
  inject _ _ := f.inj
  image _ _ := f.image
  cyclic := false

variable {N m i : Nat} {mate next : Copy P X → Option (Copy P X)}
    {T : Transfer P X} {S : Strip X P X} {V : X → Prop}

/-- On the piece, each transferred copy of a row uses a single
destination track and a single interval bijection of physical levels. -/
def PanelMaps (T : Transfer P X) (S : Strip X P X) (V : X → Prop) :=
  ∀ r i, i ≤ S.d → (∀ x, V x → (T.send (S.orientedEntry r x i)).isSome = true) →
    ∃ (p : P) (b : Bool) (f : ReturnMap X), ∀ x, V x →
      f.dom (S.level (origin S r i) x) ∧
      T.send (S.orientedEntry r x i) = some ((p,f.rho (S.level (origin S r i) x)),b)

/-- Transfer respects the ambient matching wherever both copies survive. -/
def CarriedMate (T : Transfer P X) (mate next : Copy P X → Option (Copy P X)) :=
  ∀ u v y z, mate u = some v → T.send u = some y → T.send v = some z → next y = some z

theorem CarriedMate.links (h : CarriedMate T mate next) (G : Layer X P X N mate)
    (s : Fin N) {e f : Edge P X} (inside : InRow (G.rows s) V e) (sent : Sent T.send e f) :
    next f.1 = some f.2 ∧ next f.2 = some f.1 := by
  obtain ⟨x,_,dx,j,hj,un⟩ := inside
  obtain ⟨a,b⟩ := G.links s x dx j hj
  obtain ⟨p,q⟩ := sent
  rcases un with ⟨l,r⟩|⟨l,r⟩
  · rw [l] at p
    rw [r] at q
    exact ⟨h _ _ _ _ a p q,h _ _ _ _ b q p⟩
  · rw [l] at p
    rw [r] at q
    exact ⟨h _ _ _ _ b p q,h _ _ _ _ a q p⟩


/-- A failed level bounds both traces from opposite sides. If that
single level splits, each trace may use one destination of the split. -/
theorem Data.depth_bound (D : Data T S V next) {x : X} (hx : V x) :
    D.depth false + D.depth true ≤ S.d := by
  obtain ⟨j,hj,bad⟩ := D.broken _ hx (D.inside _ hx)
  have left : D.depth false ≤ j := by
    by_cases l : j < D.depth false
    · exact False.elim (bad (((D.reaches_iff false hx (D.depth_le false)).mpr
        (Nat.le_refl _)).2 j l))
    omega
  have right : D.depth true ≤ S.d-j := by
    by_cases l : S.d-j < D.depth true
    · have rev := ((D.reaches_iff true hx (D.depth_le true)).mpr
        (Nat.le_refl _)).2 (S.d-j) l
      simp only [Strip.orientedEntry,ite_true,joined_flip,show S.d-(S.d-j) = j by omega] at rev
      exact False.elim (bad rev)
    omega
  omega

/-- Exact membership in the two traces, expressed only with old
indices, the partial transfer, and actually surviving switches. -/
theorem Data.covered_iff (G : Layer X P X N mate) (s : Fin N)
    (D : Data T (G.rows s) V next) (v : P × X) :
    (D.layer G s).covered v ↔ ∃ r x i z, V x ∧ i ≤ (G.rows s).d ∧
      reaches T (G.rows s) r x i ∧ T.send ((G.rows s).orientedEntry r x i) = some z ∧
      z.1 = v := by
  constructor
  · rintro ⟨b,i,x,hi,hx,e⟩
    have bound := Nat.le_trans hi (D.depth_le (side b))
    exact ⟨side b,x,i,_,hx,bound,(D.reaches_iff _ hx bound).mpr hi,D.arrive _ hx hi,e⟩
  · rintro ⟨r,x,i,z,hx,hi,act,sent,hz⟩
    have le := (D.reaches_iff r hx hi).mp act
    refine ⟨slot r,i,x,?_⟩
    change i ≤ D.depth (side (slot r)) ∧ V x ∧
      ((D.strip (side (slot r))).entry x i).1 = v
    rw [side_slot,Option.some.inj ((D.arrive r hx le).symm.trans sent)]
    exact ⟨le,hx,hz⟩

variable [Std.IsLinearOrder X]

theorem PanelMaps.geometry (maps : PanelMaps T S V) (cv : ConvexI V)
    (inDom : ∀ x, V x → S.dom x) (r : Bool) (j : Nat) (hj : j ≤ S.d)
    (live : ∀ x, V x → (T.send (S.orientedEntry r x j)).isSome = true) :
    Nonempty (PortChart T V (fun x => S.orientedEntry r x j)) := by
  obtain ⟨p,b,f,transfer⟩ := maps r j hj live
  let old : Strip.Chart S V := {
    toOld := id
    inside := inDom
    orient := .inl (fun _ _ _ _ e => e)
    inj := fun _ _ _ _ e => e
    full := by
      rintro a y c ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩ l h
      exact ⟨_,cv hx hz l h,rfl⟩ }
  let row := origin S r j
  have bound : row ≤ S.d := origin_le _ _ hj
  let a : Strip.Chart (asRow f p b) V := {
    toOld := S.level row
    inside := fun x hx => (transfer x hx).1
    orient := old.row_order row bound
    inj := fun x y hx hy => S.inject row bound x y (inDom x hx) (inDom y hy)
    full := old.row_image row bound }
  exact ⟨⟨p,b,fun x => f.rho (S.level row x),fun x hx => (transfer x hx).2,
    a.row_order 0 (Nat.zero_le _),a.row_image 0 (Nat.zero_le _)⟩⟩

variable [LT X] (G : Layer X P X N mate) (s : Fin N)
    (B : Book m i (G.rows s)) (E : Events B.K X) (T : Transfer P X) (a : X)
    (next : Copy P X → Option (Copy P X))

/-- Check both tips and a single failed row at the anchor. Uniform
status extends these tests to every parameter in the actual piece. -/
theorem Data.fromPiece
    (live : B.piece E T a a)
    (tips : ∀ r, (T.send ((G.rows s).tip r a)).isSome = true)
    (fail : ∃ j, j ≤ (G.rows s).d ∧ ¬ Joined T.send ((G.rows s).entry a j))
    (maps : PanelMaps T (G.rows s) (B.piece E T a))
    (carry : CarriedMate T mate next) :
    Data T (G.rows s) (B.piece E T a) next where
  convex := statusCell.convex _ _ _ _
  inside _ h := (statusCell.point h).2.1
  status _ _ h g := (statusCell.point h).2.2.trans (statusCell.point g).2.2.symm
  broken := by
    intro t ht dt
    obtain ⟨j,hj,cut⟩ := fail
    exact ⟨j,hj,fun together => cut ((statusCell.uniform _ _ _ _ t a ht dt live
      (statusCell.point live).2.1 j hj).mp together)⟩
  tips := by
    intro r x hx
    have st := (statusCell.point hx).2.2
    cases r
    · exact (congrArg Prod.fst (congrFun st ⟨0,by omega⟩)).trans (tips false)
    · exact (congrArg (fun q => q.2.1) (congrFun st ⟨(G.rows s).d,by omega⟩)).trans (tips true)
  geometry := maps.geometry (statusCell.convex _ _ _ _) (fun _ h => (statusCell.point h).2.1)
  links _ _ := carry.links G s


end MISR.Walk.Overlay.Cyclic.EndFiber

