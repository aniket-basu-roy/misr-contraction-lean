module
public import Drawings
public import Idle
@[expose] public section

namespace MISR.Integration

open Lax610153.Groups Lax610153.Spines Lax610153.Bands Lax610153.Strips
open Lax610153.Levels Lax610153.StripSchedule Lax610153.SweepCharges
open Lax610153.Extensions

variable {ι : Type} {B : Cell} {S : ι → Segment}
    {T : Finset ι} {k q b r e : ℕ} {v : Fin (m k)}

/-- In the one-level reindexing the current contact bound, all surviving
inputs and the new row recurrence hold simultaneously. -/
theorem Drawing.presented (p : Drawing B S T k v q b r e) (hk : 0 < k) :
    r ≤ c k * (q+b) ∧
    ∃ h : ℕ, Slots k h ∧ ∃ (t : Level S B h (s k)) (X : Sheet h (s k)) (j : Fin h),
      presents t.book X ∧ Q t.book X ≤ r ∧ limits S t.q.free t.A e ∧
        ∀ i ∈ T, (∃ a ∈ t.q.free, S a = S i) ∨ ∃ a, protectedAt t.book X j a ∧ a.bar = S i := by
  obtain ⟨h,room⟩ := slots_exist hk
  obtain ⟨I,ti,eq⟩ := idleTiling p.level.book
  have h4 := room.min
  have hs := (sizes hk).2.1
  have sp : 0 < s k := by omega
  obtain ⟨present,rows,live⟩ := shadow p.level p.loaded p.selected p.paths I h4 sp room.fits
    p.ready p.tiling (p.reading.raw_cap p.build.catalog p.build.history sp) ti
  refine ⟨p.build.growth hk,h,room,shadowLevel h p.level p.loaded,shadowSheet h p.selected p.paths I,
    ⟨0,by omega⟩,present,?_,p.price,?_⟩
  · rw [eq] at rows
    exact rows.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ room.max) _).trans p.size)
  · intro i hi
    rcases p.present i hi with free | ⟨a,active,bar⟩
    · exact Or.inl free
    · exact Or.inr ⟨a,(live a).mpr active,bar⟩

end MISR.Integration
