module
public import OppositeMap
public import TrackCount

/-! # One overlay of opposite images and original residual intervals -/
@[expose] public section
namespace MISR.Walk.Overlay.Plan
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}

def legs (l : List B.Atom) : List B.Leg :=
  l.flatMap fun a => [(a,false),(a,true)]

theorem legs_cons (a : B.Atom) (l : List B.Atom) :
    legs (a::l) = (a,false)::(a,true)::legs l := rfl

theorem leg_mem (l : List B.Atom) (e : B.Leg) : e ∈ legs l ↔ e.1 ∈ l := by
  obtain ⟨a,r⟩ := e
  induction l with
  | nil => simp [legs]
  | cons b l ih =>
    rw [legs_cons,List.mem_cons,List.mem_cons,ih]
    cases r <;> simp

theorem legs_nodup {l : List B.Atom} (nd : l.Nodup) : (legs l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    rw [legs_cons,List.nodup_cons,List.nodup_cons]
    exact ⟨by simp [leg_mem,ne],by simp [leg_mem,ne],ih tail⟩

theorem legs_length (l : List B.Atom) : (legs l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [legs_cons,List.length_cons,List.length_cons,ih,List.length_cons]
    omega

variable (pos : 0 < m) (l : List B.Atom)

namespace Leg
def Meets (e b : B.Leg) := e.outTrack pos = b.track ∧ ∃ x, e.image pos x ∧ b.source x

noncomputable def hits (e : B.Leg) : List B.Leg := by
  classical
  exact (legs l).filter fun b => decide (Meets pos e b)

theorem hits_iff (e b : B.Leg) : b ∈ hits pos l e ↔ b ∈ legs l ∧ Meets pos e b := by
  classical
  simp only [hits,List.mem_filter,decide_eq_true_eq]

theorem hits_nodup (nd : l.Nodup) (e : B.Leg) : (hits pos l e).Nodup :=
  (legs_nodup nd).sublist List.filter_sublist

def Visit (e b : B.Leg) (t : X) :=
  e.1.dom t ∧ e.outTrack pos = b.track ∧ b.source (e.dst pos t)

theorem meets_iff (e b : B.Leg) : Meets pos e b ↔ ∃ t, Visit pos e b t := by
  constructor
  · rintro ⟨h,_,⟨t,d,rfl⟩,g⟩
    exact ⟨t,d,h,g⟩
  · rintro ⟨t,d,h,g⟩
    exact ⟨h,_,⟨t,d,rfl⟩,g⟩

theorem visit_mem (all : ∀ a, a ∈ l) {e b : B.Leg} {t : X}
    (v : Visit pos e b t) : b ∈ hits pos l e :=
  (hits_iff pos l e b).mpr ⟨(leg_mem l b).mpr (all b.1),(meets_iff pos e b).mpr ⟨t,v⟩⟩

theorem visit_unique {e b d : B.Leg} {t : X}
    (v : Visit pos e b t) (w : Visit pos e d t) : b = d :=
  source_unique (v.2.1.symm.trans w.2.1) v.2.2 w.2.2

theorem visit_convex [Std.IsLinearOrder X] (full : B.Full) (e b : B.Leg) :
    ConvexI (Visit pos e b) := by
  have h := pull_interval e.1.piece.pair.convex (b.source_interval full) (e.dst_order pos)
  intro x y z a c xy yz
  have g := h ⟨a.1,a.2.2⟩ ⟨c.1,c.2.2⟩ xy yz
  exact ⟨g.1,a.2.1,g.2⟩

/-- The pullback has exactly the desired post-installation meaning.
Both endpoints range over the full pending maps. -/
theorem visit_iff (W : Policy J X m N) (p : B.Point) (r : Bool) (b : B.Leg) :
    Visit pos (B:=B) (p.atom,r) b p.t ↔
      ∃ (y : X) (_ : b.1.dom y) (k : Fin m),
        B.Opposite W k (p.tip r) (b.1.piece.pair.tip b.2 y) := by
  let e : B.Leg := (p.atom,r)
  have d : e.1.dom p.t := p.live
  have equiv (y : X) (hy : b.1.dom y) :
      (∃ k : Fin m, B.Opposite W k (p.tip r) (b.1.piece.pair.tip b.2 y)) ↔
        e.outTrack pos = b.track ∧ e.dst pos p.t = b.src y := by
    let q : B.Point := ⟨b.1,y,hy⟩
    have far := e.detects pos d (q.free b.2)
    rw [e.opposite_eq pos d] at far
    have id : q.tip b.2 = atLevel b.track (b.src y) := rfl
    rw [id,atLevel_eq] at far
    exact (exists_congr fun k => opposite_iff (p:=p) (d:=q) (r:=r) (s:=b.2)
      (W:=W) (k:=k)).trans far
  constructor
  · rintro ⟨_,h,y,hy,eq⟩
    exact ⟨y,hy,(equiv y hy).mpr ⟨h,eq.symm⟩⟩
  · rintro ⟨y,hy,k,h⟩
    obtain ⟨a,c⟩ := (equiv y hy).mp ⟨k,h⟩
    exact ⟨d,a,y,hy,c.symm⟩

theorem faces_iff (W : Policy J X m N) (p : B.Point) (r : Bool) (a : B.Atom) :
    Faces W p r a ↔ ∃ s, Visit pos (B:=B) (p.atom,r) (a,s) p.t := by
  constructor
  · rintro ⟨⟨u,y,hy⟩,s,k,h,g⟩
    change u = a at h
    subst u
    exact ⟨s,(visit_iff pos W p r (a,s)).mpr ⟨y,hy,k,g⟩⟩
  · rintro ⟨s,v⟩
    obtain ⟨y,hy,k,h⟩ := (visit_iff pos W p r (a,s)).mp v
    exact ⟨⟨a,y,hy⟩,s,k,rfl,h⟩

theorem sum_hits [LT X] [Std.IsLinearOrder X] [Std.LawfulOrderLT X]
    (full : B.Full) (nd : l.Nodup) :
    ((legs l).map fun e => (hits pos l e).length).sum ≤ 4*l.length := by
  have h := track_count (legs l) (legs_nodup nd) (fun e => e.outTrack pos) track
    (fun e => e.image pos) source (fun e => e.image_interval pos full)
    (fun e => e.source_interval full) (image_unique pos) source_unique
    (hits pos l) (hits_nodup pos l nd) (hits_iff pos l)
  rw [legs_length] at h
  omega

end Leg
end MISR.Walk.Overlay.Plan
