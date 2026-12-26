module
public import BirthResult
@[expose] public section

/-! Physical native charts on a cyclic strip. None of the fields mentions
a coarse slice, a subdivision, a surviving input, or a lifted word. -/
namespace MISR.Integration.Destination.Native
open Lax610153.Groups Lax610153.TimeRanges Lax610153.Walks Lax610153.Bands
open Lax610153.CyclicStrip Lax610153.CycleDivision Lax610153Proofs
open MISR.Walk MISR.Walk.Overlay MISR.Walk.Overlay.Cyclic
open MISR.Walk.Opened (Run Grid zone zone_mono)

variable {m i : ℕ} {T : Strip ℝ (Set Cell) ℝ}
abbrev Physical := Strip ℝ (Set Cell) ℝ

structure Mount {T : Physical} (D : Book m i T) where
  addr : D.K → ℝ → ℝ
  side : D.K → Bool
  paired : Tick → Option Tick
  deterministic : ∀ Q : Run D.system, Q.permits i → ∀ e ∈ Q.path, paired e.1 = some e.2
  seeds : ∀ b x d, (D.system.grid b).Own d x →
    ∃ u, (D.system.grid b).Own 0 u ∧ (D.system.grid b).orbit u d = x
  realize : ∀ Q : Run D.system, Q.permits i → ∀ j, j ≤ Q.n →
    let t := addr Q.b (Q.point j)
    let r := legAt (side Q.b) Q.rev
    T.dom t ∧ T.tip r t = Q.entry j ∧ T.tip (!r) t = Q.exit j ∧
      outward (matchOf paired) (T.entry t) T.d r = Q.part j
  between : ∀ b l r x y, l < D.system.width b → r < D.system.width b →
    (D.system.grid b).Own l x → (D.system.grid b).Own r y →
    ∀ t, min (addr b x) (addr b y) ≤ t → t ≤ max (addr b x) (addr b y) →
      ∃ v, min x y ≤ v ∧ v ≤ max x y ∧ addr b v = t
  link : ∀ b l r x y, l < D.system.width b → r < D.system.width b →
    (D.system.grid b).Own l x → (D.system.grid b).Own r y →
    D.turn (D.system.pin b true x,D.system.pin b false y) → (D.system.grid b).f x = y

/-- Authorization uses an actual permitted run, before any subdivision. -/
def Authorized {T : Physical} (D : Book m i T) (e : Tick × Tick) : Prop :=
  ∃ Q : Run D.system, Q.permits i ∧ e ∈ Q.path

def AuthorizedPart {T : Physical} (D : Book m i T) (paired : Tick → Option Tick) (t : ℝ) (r : Bool) :=
  ∃ Q : Run D.system, Q.permits i ∧ outward (matchOf paired) (T.entry t) T.d r = Q.path

namespace Mount
variable {D : Book m i T} (H : Mount D)

structure Phase {T : Physical} (D : Book m i T) where
  b : D.K
  k : ℕ
  valid : k < (D.system.family b).size
  who : (D.system.family b).atIdx k = i
  enabled : k ≠ D.system.omitted b
  z : ℕ

variable (q : Phase D)

def Own (t : ℝ) :=
  ∃ x d, d < D.system.width q.b ∧ (D.system.grid q.b).Own d x ∧
    zone (D.system.family q.b).size q.k d = q.z ∧ H.addr q.b x = t

theorem part0 {x : ℝ} {d : ℕ} (hd : d < D.system.width q.b)
    (hx : (D.system.grid q.b).Own d x) (r : Bool) :
    T.dom (H.addr q.b x) ∧ T.tip (legAt (H.side q.b) r) (H.addr q.b x) = D.system.pin q.b r x ∧
    AuthorizedPart D H.paired (H.addr q.b x) (legAt (H.side q.b) r) := by
  obtain ⟨u,seed,eq⟩ := H.seeds _ _ _ hx
  let Q : Run D.system := ⟨q.b,u,seed,d,d,le_rfl,hd,r⟩
  have ok : Q.permits i := ⟨q.k,q.valid,q.who,q.enabled,rfl⟩
  have p : Q.point 0 = x := by
    change (D.system.grid q.b).orbit u (if r then d-0 else d+0) = x
    simpa using eq
  have ot := H.realize Q ok 0 (Nat.zero_le _)
  dsimp only [Run.entry] at ot
  rw [p] at ot
  refine ⟨ot.1,ot.2.1,Q,ok,?_⟩
  rw [Run.path,show Q.n = 0 by change d - d = 0; omega,Opened.chain]
  exact ot.2.2.2

theorem atPin {x : ℝ} {d : ℕ} (hd : d < D.system.width q.b)
    (hx : (D.system.grid q.b).Own d x) (r : Bool) :
    T.tip r (H.addr q.b x) = D.system.pin q.b (legAt (H.side q.b) r) x := by
  have h := (H.part0 q hd hx (legAt (H.side q.b) r)).2.1
  rw [show legAt (H.side q.b) (legAt (H.side q.b) r) = r by
    cases H.side q.b <;> cases r <;> rfl] at h
  exact h

theorem unique {u : Phase D} {t : ℝ} (a : H.Own q t) (b : H.Own u t) : q = u := by
  obtain ⟨x,d,hd,hx,zx,rfl⟩ := a
  obtain ⟨y,e,he,hy,zy,same⟩ := b
  have pin := H.atPin q hd hx false
  rw [← same,H.atPin u he hy false] at pin
  obtain ⟨be,_,rfl⟩ := D.system.unique _ _ _ _ _ _ _ _ he hd hy hx pin
  rcases q with ⟨b,k,hk,ok,_,z⟩
  rcases u with ⟨b',k',hk',ok',_,z'⟩
  dsimp only at *
  subst b'
  have ek := (D.system.family b).distinct k k' hk hk' (ok.trans ok'.symm)
  subst k'
  have ed := (D.system.grid b).owner_unique hy hx
  subst e
  rw [← zy,← zx]

end Mount
end MISR.Integration.Destination.Native
