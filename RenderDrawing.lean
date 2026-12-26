module
public import RenderFrame
public import GlobalLanding
@[expose] public section

/-! From the list counts of a contraction to the drawing at that scale.
Neither the scalar size inequality for the output, nor any rendering or
incidence certificate for the paths, is a premise. -/
namespace MISR.Integration.Destination.Native.Render
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Bands Lax610153.CyclicStrip
open Lax610153.Spines Lax610153.Levels Lax610153.RowAccounting
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Integration.Global
open scoped Classical

variable {ι : Type} {B : Cell} {S : ι → Segment} {k e : ℕ}
    {g h : Level S B (m k) (s k)} {D : FrameData g}
    {A : Landing D h e} {F : Stage h}

structure CountsFrom (A : Landing D h e) (F : Stage h) where
  catalog : Catalog (m k) F.L
  t : ℕ
  stop : t ≤ rounds (m k)
  lists : ℕ → ℕ
  pending : ℕ → ℕ
  first : lists 0 ≤ Plan.Round.total (m k) A.Y
  atoms : pending 0 ≤ A.P.ids.length
  roundsData : ∀ j, j < t →
    Counts (m k) (lists j) (pending j) (lists (j+1)) (pending (j+1))
  last : Plan.Round.total (m k) F.L ≤ lists t

namespace CountsFrom
variable (c : CountsFrom A F)

noncomputable def rebuild (hk : 0 < k) :
    Rebuild (Set Cell) ℝ k D.size h.A.M.ncard F.frame.size where
  N := F.N
  mate := F.mate
  layers := F.L
  catalog := c.catalog
  history := F.history
  t := c.t
  stop := c.stop
  S := c.lists
  pending := c.pending
  pad := Global.pad h
  initial := (Nat.add_le_add (Nat.add_le_add_left c.first _) c.atoms).trans (A.allowance hk)
  data := c.roundsData
  finalCount := c.last
  output := F.cost

noncomputable def drawing (hk : 0 < k) (active : h.A.M.Nonempty) (v : Fin (m k))
    {U : Finset ι} (live : ∀ i ∈ U, F.frame.present v i) :
    Drawing B S U k v D.size h.A.M.ncard F.frame.size e where
  level := h
  loaded := active
  spines := rfl
  price := ⟨A.step.sidesFree,A.step.cutsFree⟩
  build := c.rebuild hk
  selected := F.frame.M v
  paths := F.frame.W v
  reading := F.frame.read v
  common := F.common
  rings := F.frame.rings v
  reverse := F.frame.reverse v
  away := F.frame.away v
  tiling := F.frame.tiling v
  size := F.frame.vertex_cost v
  present := fun i hi => F.frame.present_protected (live i hi)

include c in
theorem drawings (hk : 0 < k) (active : h.A.M.Nonempty) {U : Fin (m k) → Finset ι}
    (live : ∀ v, ∀ i ∈ U v, F.frame.present v i) :
    F.frame.size ≤ Integration.c k * (D.size + h.A.M.ncard) ∧
    ∀ v, ∃ p : Drawing B S (U v) k v D.size h.A.M.ncard F.frame.size e, p.level = h :=
  ⟨(c.rebuild hk).growth hk,fun v => ⟨c.drawing hk active v (live v),rfl⟩⟩

end CountsFrom
end MISR.Integration.Destination.Native.Render
