module
public import StaggerRead

@[expose] public section
namespace MISR.Walk.Overlay.Plan.Round
variable {J X P : Type} [LE X] {m N : Nat} {mate : Copy P X → Option (Copy P X)}
    {L : Nat → Layer X P X N mate} {B : Plan J X m L}
variable (R : Round B) [Std.IsLinearOrder X]
open Marked Opened Lean.Grind
variable [LT X] [Std.LawfulOrderLT X] [Field X] [OrderedRing X]
variable (U : Displays B) {M : Nat} (out : Nat → Layer X P X M R.next)
    (h : R.Packed (R.table U) out)
include h

/-- Every factor allowed by the opened geometry is actually offered. -/
theorem phase_offered {a : Label J m N} (k : Fin m) {w : Word (Copy P X)}
    (p : R.phase (U a) k.val w) : oldOffers out k.val w := by
  by_cases nil : w = []
  · exact .inl nil
  obtain ⟨hk,ne,tab,touch⟩ := R.phase_realized U (k:=k) p
  exact .inr (.inr ((R.loop_normal U out h k nil).mpr (.inr ⟨a,hk,ne,tab,touch⟩)))

/-- The first hit selects an atom in physical coordinates. Any flagged
occurrence works, even if its parameter is auxiliary or a singleton. -/
theorem locate {w : Word (Copy P X)} (k : Fin m) (off : oldOffers out k.val w)
    (multi : 2 ≤ hits R.flag w) :
    ∃ a : Label J m N, R.phase (U a) k.val w ∧
      ∀ e ∈ w, R.flag e = true → ReturnAt B a e := by
  have ne : w ≠ [] := by intro nil; rw [nil,hits] at multi; omega
  rcases off with nil|path|loop
  · contradiction
  · have := R.path_hits _ out h k path
    omega
  · rcases (R.loop_normal U out h k ne).mp loop with old|⟨a,_,_,p,_⟩
    · have := R.loop_old_hits k old
      omega
    · exact ⟨a,p.2.2.resolve_left (by omega),fun _ he => R.table_flagged U p he⟩

theorem common_atom {a : Label J m N} {w : Word (Copy P X)}
    (multi : 2 ≤ hits R.flag w) {e : Copy P X × Copy P X} (he : e ∈ w)
    (hit : R.flag e = true) (own : B.Reserved a e.1) (k : Fin m) :
    oldOffers out k.val w ↔ R.phase (U a) k.val w := by
  constructor
  · intro off
    obtain ⟨b,p,read⟩ := R.locate U out h k off multi
    have eq := own.unique (read _ he hit).owner
    rw [eq]
    exact p
  · exact R.phase_offered U out h k

theorem common_phase {w : Word (Copy P X)} (k : Fin m) (off : oldOffers out k.val w)
    (multi : 2 ≤ hits R.flag w) :
    ∃ a : Label J m N, (∀ e ∈ w, R.flag e = true → ReturnAt B a e) ∧
      ∀ i : Fin m, oldOffers out i.val w ↔ R.phase (U a) i.val w := by
  obtain ⟨a,_,read⟩ := R.locate U out h k off multi
  obtain ⟨x,e,y,eq,_,hit,_⟩ := first_hit (show 0 < hits R.flag w by omega)
  have mem : e ∈ w := by rw [eq]; simp
  exact ⟨a,read,R.common_atom U out h multi mem hit (read _ mem hit).owner⟩

theorem all_witnesses (j : Nat) (hj : j < m) (w : Word (Copy P X))
    (off : oldOffers out j w) (multi : 2 ≤ hits R.flag w) :
    BlockData m (oldOffers L) (oldOffers out) R.flag w := by
  let k : Fin m := ⟨j,hj⟩
  obtain ⟨a,_,all⟩ := R.common_phase U out h k off multi
  exact R.phase_block U k ((all k).mp off) multi (oldOffers out) fun i hi => (all ⟨i,hi⟩).mp

/-- No closure hypothesis on the old cyclic word tables is used here. -/
theorem simultaneous (hi : Invariant m (oldOffers L)) : Invariant m (oldOffers out) := by
  have omitBoth := R.omissions _ out h (R.no_omitted U out h)
  exact stagger_invariant hi R.flag (R.unchanged U out h)
    (fun e he => (omitBoth e he).1) (fun e he => (omitBoth e he).2)
    (R.split_word U out h) (R.all_witnesses U out h) R.flag_path

/-- Recover the original interface for histories with prefix closure. -/
noncomputable def localStep (closed : PrefixClosed m (oldOffers L)) :
    LocalRound m (oldOffers L) (oldOffers out) where
  F := R.flag
  M := matchOf mate
  closed := closed
  unchanged := R.unchanged U out h
  omitLeft e he := (R.omissions _ out h (R.no_omitted U out h) e he).1
  omitRight e he := (R.omissions _ out h (R.no_omitted U out h) e he).2
  split := R.split_word U out h
  block := R.all_witnesses U out h

theorem history (closed : PrefixClosed m (oldOffers L)) (prev : Built m (Copy P X) (oldOffers L)) :
    Built m (Copy P X) (oldOffers out) :=
  prev.localRound (R.localStep U out h closed)

end MISR.Walk.Overlay.Plan.Round

