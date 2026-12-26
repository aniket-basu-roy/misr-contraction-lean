module
public import FirstMax
public import FarLevel

/-! # Two interval families on physical tracks

A track records the panel and port. Its coordinate is the level.
The opposite image is the entire image of the primitive path, including
those far terminals that do not belong to any residual atom.
-/
@[expose] public section
namespace MISR.Walk.Overlay.Plan
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}

def atLevel (track : P × Bool) (x : X) : Copy P X := ((track.1,x),track.2)

omit [LE X] in
theorem atLevel_eq {a b : P × Bool} {x y : X} :
    atLevel a x = atLevel b y ↔ a = b ∧ x = y :=
  ⟨fun h => ⟨congrArg (fun z => (z.1.1,z.2)) h,congrArg (fun z => z.1.2) h⟩,
    fun ⟨h,g⟩ => by rw [h,g]⟩

def Full (B : Plan J X m L) := ∀ a : B.Atom, a.piece.FullLegs

namespace Leg
variable (e : B.Leg) (pos : 0 < m)

def track : P × Bool := (e.1.piece.pair.panel e.2,e.1.piece.pair.port e.2)

def src := e.1.piece.pair.level e.2

def source (y : X) := ∃ t, e.1.dom t ∧ e.src t = y

noncomputable def opposite := e.1.piece.far e.1.parent.2 (e.winner pos) e.2

noncomputable def outTrack := e.1.piece.farTrack e.1.parent.2 (e.winner pos) e.2

noncomputable def dst := e.1.piece.farLevel e.1.parent.2 (e.winner pos) e.2

def image (y : X) := ∃ t, e.1.dom t ∧ e.dst pos t = y

theorem tip_eq (t : X) : e.1.piece.pair.tip e.2 t = atLevel e.track (e.src t) := rfl

theorem opposite_eq {t : X} (h : e.1.dom t) :
    e.opposite pos t = atLevel (e.outTrack pos) (e.dst pos t) :=
  e.1.piece.far_spec _ _ _ (e.1.cell h)

theorem across {t : X} (h : e.1.dom t) :
    (L (e.winner pos).val).Across (e.1.piece.pair.tip e.2 t) (e.opposite pos t) :=
  e.1.piece.far_across _ _ _ (e.1.cell h)

theorem detects {t : X} (h : e.1.dom t) {y : Copy P X} (free : mate y = none) :
    (∃ k : Fin m, (L k.val).Across (e.1.piece.pair.tip e.2 t) y) ↔ e.opposite pos t = y :=
  e.detect pos h (e.across pos h) free

theorem tip_injective {a b : B.Leg} {x y : X} (hx : a.1.dom x) (hy : b.1.dom y)
    (eq : a.1.piece.pair.tip a.2 x = b.1.piece.pair.tip b.2 y) : a = b ∧ x = y := by
  have h := Point.unique (p:=⟨a.1,x,hx⟩) (d:=⟨b.1,y,hy⟩) (r:=a.2) (q:=b.2) eq
  exact ⟨Prod.ext (congrArg Point.atom h.1) h.2,congrArg Point.t h.1⟩

/-- No requirement on the mate or residual ownership of the common
far copy. The two backward walks have globally free GOALS. -/
theorem opposite_injective {a b : B.Leg} {x y : X} (hx : a.1.dom x) (hy : b.1.dom y)
    (eq : a.opposite pos x = b.opposite pos y) : a = b ∧ x = y := by
  have left := (a.across pos hx).symm
  rw [eq] at left
  exact tip_injective (a:=a) (b:=b) hx hy (left.unique (b.across pos hy).symm
    (a.1.piece.free x hx a.2) (b.1.piece.free y hy b.2))

theorem source_unique {a b : B.Leg} {z : X} (t : a.track = b.track)
    (h : a.source z) (g : b.source z) : a = b := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := g
  apply (tip_injective (a:=a) (b:=b) hx hy ?_).1
  rw [a.tip_eq,b.tip_eq,t,ex,ey]

theorem image_unique {a b : B.Leg} {z : X} (t : a.outTrack pos = b.outTrack pos)
    (h : a.image pos z) (g : b.image pos z) : a = b := by
  obtain ⟨x,hx,ex⟩ := h
  obtain ⟨y,hy,ey⟩ := g
  apply (opposite_injective pos (a:=a) (b:=b) hx hy ?_).1
  rw [a.opposite_eq pos hx,b.opposite_eq pos hy,t,ex,ey]

theorem src_inj {x y : X} (hx : e.1.dom x) (hy : e.1.dom y)
    (h : e.src x = e.src y) : x = y :=
  e.1.piece.pair.inject _ _ _ hx hy h

theorem dst_inj {x y : X} (hx : e.1.dom x) (hy : e.1.dom y)
    (h : e.dst pos x = e.dst pos y) : x = y :=
  e.1.piece.far_inj _ _ _ (e.1.cell hx) (e.1.cell hy) h

theorem source_interval (full : B.Full) : ConvexI e.source := full e.1 e.2

theorem source_order : Oriented e.1.dom e.src := e.1.piece.pair.order e.2

variable [Std.IsLinearOrder X]

theorem image_interval (full : B.Full) : ConvexI (e.image pos) := by
  have h := e.1.piece.far_image e.1.parent.2 (e.winner pos) e.2 (full e.1)
  simp only [e.1.cell_iff] at h
  exact h

theorem dst_order : Oriented e.1.dom (e.dst pos) := by
  have h := e.1.piece.far_order e.1.parent.2 (e.winner pos) e.2
  have eq : e.1.piece.cell e.1.parent.2 = e.1.dom := funext fun x => propext (e.1.cell_iff x)
  rw [eq] at h
  exact h

end Leg
end MISR.Walk.Overlay.Plan
