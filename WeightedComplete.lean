module
public import WeightedPTAS
@[expose] public section

/-! Public theorem with no reference to the dissection, the table, or
a width-dependent interpreter allowance. The time bound itself suffices
as interpreter fuel. -/
namespace MISR.Statement
open Lax610153.BitTree Lax610153.BitStacks Lax610153.Ranking
open Lax610153.Definitions Lax610153.BinaryTime Lax610153.BitDecoder
open Lax263307.WeightedIndependentSet

/-- Weighted MISR on rational input, including empty instances. With touch=true,
only intersections of interiors are forbidden. With touch=false the input may
contain points and segments and all closed intersections are forbidden. -/
theorem weighted_misr :
    ∃ (p : Code) (C d : ℕ), 0 < C ∧ 0 < d ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      let k := ⌈1 / ε⌉₊
      let δ := 1 / (k : ℚ)
      ∀ {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) (w : Fin n → ℚ),
      (∀ i, validBox a (B i)) → (∀ i, 0 ≤ w i) →
      let N := Lax610153.MainTime.instanceLength B w
      let limit := (max n 2) ^ (2^(C*k)) * (N+2)^d
      let start := initial (bits (input δ a B w))
      ∃ (out : List Bool) (S : Family n) (t : ℕ),
        Runs p start (initial out) t ∧
        execute limit p start = some (initial out,t) ∧
        t ≤ limit ∧ decodeAnswer n out = some S ∧
        Independent a B S ∧ ∀ U : Family n, Independent a B U →
          (1-ε) * (weight w U : ℝ) ≤ weight w S := by
  obtain ⟨p,C,d,hC,hd,alg⟩ := MISR.Integration.Weighted.ptas
  refine ⟨p,C,d,hC,hd,?_⟩
  intro ε pos small k δ n a B w ok nn N limit start
  obtain ⟨y,t,ans,exec,bound,ind,quality⟩ := alg ε pos small a B w ok nn
  have run := (Lax610153Proofs.execute_sound exec).1
  exact ⟨bits y,_,t,run,Lax610153Proofs.execute_ok run bound,bound,ans,ind,quality⟩

end MISR.Statement
