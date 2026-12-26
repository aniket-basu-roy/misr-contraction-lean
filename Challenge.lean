module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Interval.Set.Disjoint
@[expose] public section

/-!
Independent specification for weighted MISR. No project imports.
The box conventions, machine semantics, answer decoder and input model are
extracted from Sándor Kisfaludi-Bak's Lax 610153 at revision
5efe45791efa80dfa1f3fb14acf38370afbe6f3f (Apache-2.0).
The definition of weight comes from Édouard Bonnet's Lax 263307 at
68b2d26aa2075e2ef80fd9d355ea748d2a818fd1. See NOTICE and laxdep.
Only definitions needed to express the theorem are included below.
-/


namespace Lax263307.WeightedIndependentSet

def weight {n : ℕ} (w : Fin n → ℚ) (I : Finset (Fin n)) : ℚ :=
  ∑ v ∈ I, w v

end Lax263307.WeightedIndependentSet

namespace Lax610153.Ranking

structure Interval (α : Type*) where
  lo : α
  hi : α

structure Box (α : Type*) where
  x : Interval α
  y : Interval α

end Lax610153.Ranking

namespace Lax610153.Definitions
open Lax610153.Ranking

abbrev Family (n : ℕ) := Finset (Fin n)
abbrev Point := ℝ × ℝ
abbrev Region := Set Point

def proper {α : Type} [LT α] (B : Box α) : Prop :=
  B.x.lo < B.x.hi ∧ B.y.lo < B.y.hi

/-- Closed rectangles may be segments or points. The interior-intersection
convention requires positive width and height. -/
def validBox {α : Type} [LT α] [LE α] (touch : Bool) (B : Box α) : Prop :=
  if touch then proper B else B.x.lo ≤ B.x.hi ∧ B.y.lo ≤ B.y.hi

def occupied (touch : Bool) (B : Box ℚ) : Region :=
  if touch then Set.Ioo (B.x.lo : ℝ) B.x.hi ×ˢ Set.Ioo (B.y.lo : ℝ) B.y.hi
  else Set.Icc (B.x.lo : ℝ) B.x.hi ×ˢ Set.Icc (B.y.lo : ℝ) B.y.hi

variable {n : ℕ}

def Independent (touch : Bool) (R : Fin n → Box ℚ) (S : Family n) : Prop :=
  (S : Set (Fin n)).PairwiseDisjoint (fun i => occupied touch (R i))

end Lax610153.Definitions

namespace Lax610153.BitTree

inductive T where
  | z
  | p (a b : T)
  deriving DecidableEq, Repr

def bits : T → List Bool
  | .z => [false]
  | .p a b => true :: (bits a ++ bits b)

def flag (b : Bool) : T := if b then .p .z .z else .z

end Lax610153.BitTree

namespace Lax610153.Computing

open Lax610153.BitTree

def unary : ℕ → T
  | 0 => .z
  | n+1 => .p .z (unary n)

def binary (n : ℕ) : T :=
  if h : n = 0 then .z
  else .p (flag (decide (n%2=1))) (binary (n/2))
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

end Lax610153.Computing

namespace Lax610153.BitStacks

open Lax610153.BitTree

inductive Stack where
  | main
  | left
  | right
  | count
  deriving DecidableEq, Repr

abbrev Config := Stack → List Bool

def mkStackConfig (main left right count : List Bool) : Config
  | .main => main
  | .left => left
  | .right => right
  | .count => count

def initial (x : List Bool) : Config := mkStackConfig x [] [] []

def Config.set (s : Config) (r : Stack) (x : List Bool) : Config :=
  fun q => if q = r then x else s q

inductive Test where
  | nonempty
  | topTrue
  deriving DecidableEq, Repr

def Test.check (test : Test) : List Bool → Bool
  | [] => false
  | b :: _ => match test with
    | .nonempty => true
    | .topTrue => b

inductive Code where
  | skip
  | push (r : Stack) (b : Bool)
  | pop (r : Stack)
  | seq (first next : Code)
  | branch (r : Stack) (test : Test) (yes no : Code)
  | iterate (body : Code) (r : Stack) (test : Test) (next : Code)
  deriving Repr

/-- An iteration executes its body, tests a stack, and on success executes
the continuation before repeating. An empty pop has no execution. -/
inductive Runs : Code → Config → Config → ℕ → Prop where
  | skip (s : Config) : Runs .skip s s 0
  | push (s : Config) (r : Stack) (b : Bool) :
      Runs (.push r b) s (s.set r (b :: s r)) 1
  | pop {s : Config} {r : Stack} {b : Bool} {rest : List Bool} (h : s r = b :: rest) :
      Runs (.pop r) s (s.set r rest) 1
  | seq {first next : Code} {s mid out : Config} {i j : ℕ} :
      Runs first s mid i → Runs next mid out j → Runs (.seq first next) s out (i+j)
  | yes {r : Stack} {test : Test} {yes no : Code} {s out : Config} {i : ℕ} :
      test.check (s r) = true → Runs yes s out i → Runs (.branch r test yes no) s out (i+1)
  | no {r : Stack} {test : Test} {yes no : Code} {s out : Config} {i : ℕ} :
      test.check (s r) = false → Runs no s out i → Runs (.branch r test yes no) s out (i+1)
  | stop {body next : Code} {r : Stack} {test : Test} {s out : Config} {i : ℕ} :
      Runs body s out i → test.check (out r) = false → Runs (.iterate body r test next) s out (i+1)
  | more {body next : Code} {r : Stack} {test : Test} {s mid step out : Config} {i j k : ℕ} :
      Runs body s mid i → test.check (mid r) = true → Runs next mid step j →
      Runs (.iterate body r test next) step out k → Runs (.iterate body r test next) s out (i+j+k+1)

/-- Interpret a post-tested loop using the same fuel accounting as its
primitive operations. One unit is reserved for each test. -/
def executeIteration (body next : ℕ → Config → Option (Config × ℕ))
    (r : Stack) (test : Test) (fuel : ℕ) (s : Config) : Option (Config × ℕ) :=
  match fuel with
  | remaining+1 => do
    let (mid, i) ← body remaining s
    if test.check (mid r) then
      let (step, j) ← next (remaining-i) mid
      let (out, k) ← executeIteration body next r test (remaining-i-j) step
      return (out, i+j+k+1)
    else
      return (mid, i+1)
  | 0 => none
termination_by fuel
decreasing_by omega

/-- Execute stack code with a budget for its primitive operations.
Sequencing itself carries no charge. -/
def execute (fuel : ℕ) (p : Code) (s : Config) : Option (Config × ℕ) :=
  match p with
  | .skip => some (s,0)
  | .push r b =>
    match fuel with
    | _+1 => some (s.set r (b :: s r),1)
    | 0 => none
  | .pop r =>
    match fuel, s r with
    | _+1, _ :: tail => some (s.set r tail,1)
    | _, _ => none
  | .seq first next => do
    let (mid, i) ← execute fuel first s
    let (out, j) ← execute (fuel-i) next mid
    return (out, i+j)
  | .branch r test yes no =>
    match fuel with
    | remaining+1 => do
      let (out, i) ← if test.check (s r) then execute remaining yes s else execute remaining no s
      return (out, i+1)
    | 0 => none
  | .iterate body r test next =>
    executeIteration (fun budget => execute budget body) (fun budget => execute budget next) r test fuel s
termination_by structural p

end Lax610153.BitStacks

namespace Lax610153.BitDecoder

open Lax610153.BitTree Lax610153.Definitions

/-- Parse a single prefix tree, leaving any following bits for the caller. -/
def parseTree : ℕ → List Bool → Option (T × List Bool)
  | 0, _ => none
  | _+1, [] => none
  | _+1, false :: xs => some (.z, xs)
  | fuel+1, true :: xs => do
    let (a, afterA) ← parseTree fuel xs
    let (b, afterB) ← parseTree fuel afterA
    return (.p a b, afterB)

def readUnary : T → Option ℕ
  | .z => some 0
  | .p .z tail => (readUnary tail).map Nat.succ
  | .p (.p _ _) _ => none

def readFamily (n : ℕ) : T → Option (Family n)
  | .p index tail => do
    let k ← readUnary index
    if hk : k < n then
      let s ← readFamily n tail
      let i : Fin n := ⟨k,hk⟩
      if i ∈ s then none else some (insert i s)
    else
      none
  | .z => some ∅

/-- Decode one complete machine answer at the given input size. -/
def decodeAnswer (n : ℕ) (xs : List Bool) : Option (Family n) :=
  match parseTree xs.length xs with
  | some (t, []) => readFamily n t
  | _ => none

end Lax610153.BitDecoder

namespace Lax610153.BinaryTime
open Lax610153.BitTree Lax610153.Computing Lax610153.Ranking

def encodeRat (x : ℚ) : T :=
  .p (flag (decide (x.num < 0))) (.p (binary x.num.natAbs) (binary x.den))

def encodeBox (b : Box ℚ) : T :=
  .p (encodeRat b.x.lo) (.p (encodeRat b.x.hi) (.p (encodeRat b.y.lo) (encodeRat b.y.hi)))

def encodeRows : List (Box ℚ × ℚ) → T
  | [] => .z
  | (b,x)::rest => .p (.p (encodeBox b) (encodeRat x)) (encodeRows rest)

def ratBits (x : ℚ) := 1 + (Nat.log 2 x.num.natAbs + 1) + (Nat.log 2 x.den + 1)

def rowBits (p : Box ℚ × ℚ) :=
  ratBits p.1.x.lo + ratBits p.1.x.hi + ratBits p.1.y.lo + ratBits p.1.y.hi + ratBits p.2

variable {n : ℕ}

def input (ε : ℚ) (a : Bool) (B : Fin n → Box ℚ) (v : Fin n → ℚ) : T :=
  .p (unary n) (.p (flag a) (.p (encodeRat ε) (encodeRows (List.ofFn fun i => (B i,v i)))))

end Lax610153.BinaryTime

namespace Lax610153.MainTime

open Lax610153.BinaryTime Lax610153.Ranking

def instanceLength {n : ℕ} (B : Fin n → Box ℚ) (v : Fin n → ℚ) :=
  1 + n + ((List.ofFn fun i => (B i,v i)).map rowBits).sum

end Lax610153.MainTime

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
  sorry

end MISR.Statement

