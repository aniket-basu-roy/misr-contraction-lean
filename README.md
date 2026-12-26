# Synchronized Contraction for Rectangle Packing

**Lean 4.35.0, 26 December 2026.** The main theorem is
[`MISR.Statement.weighted_misr`](WeightedComplete.lean).
One finite deterministic four-stack binary program and two absolute positive integers
C and d work for every real accuracy 0 < ε < 1. Put k = ⌈1/ε⌉. The input header
contains 1/k. For n indexed rectangles and instance length N, the program
returns an independent family of weight at least (1−ε) times that of every
independent family within

    max(n,2)^(2^(C*k)) * (N+2)^d

primitive stack operations. The charged execution relation and the fuelled
interpreter give the same output and step count. The theorem includes successful
decoding of the complete output bits. The width, the dissection and the comparison
family are absent from the program input.

Coordinates and weights are rational. Weights are nonnegative. For interior
disjointness (true) both dimensions must be positive. Closed disjointness (false)
permits segments and points. The theorem includes n = 0 and 1. The size N counts
one plus n plus the bit costs of the four coordinates and the weight of each row.
Each reduced rational contributes its sign and at least one bit per magnitude.
The header cost is absorbed in the exponent. [WeightedRational.lean](WeightedRational.lean)
also proves a uniform guarantee for the original rational ε on tape. In that
version the size factor counts the exact accuracy header.

## Proof map

| Module | Main declaration or argument |
|---|---|
| [SegmentComplete](SegmentComplete.lean) | Deferred installation and unconditional segment dissection |
| [ExplicitWidth](ExplicitWidth.lean) | `Global.quantitative` isolates a fraction 1−1/(64r) at width L^17 |
| [WeightedLift](WeightedLift.lean) | Weighted copies, orientation averaging, disk recursion and `Weighted.grid` |
| [WeightedMachine](WeightedMachine.lean) | Four capped powers and one uniform compiler witness |
| [WeightedExponent](WeightedExponent.lean) and [WeightedTime](WeightedTime.lean) | Absorb the header and fixed polynomial overhead |
| [WeightedPTAS](WeightedPTAS.lean) | `MISR.Integration.Weighted.ptas` identifies the family with the table output |
| [WeightedComplete](WeightedComplete.lean) | The implementation-independent binary theorem |
| [WeightedRational](WeightedRational.lean) | `MISR.Integration.Weighted.rational_ptas` for a direct rational header |

Use r = k+2 to ensure r > 2. With L = 2^(1057·8712·r), the rectangle
width W = L^130 satisfies W ≤ 2^(3591347760 k). The table only needs
min(n+1,W). A separate short-input branch handles n < W. The existence
proof allows classical selection of geometric witnesses. These witnesses
are used in the approximation proof and are never enumerated by the machine.

The [proof note](docs/misr-weighted-proof-checkpoint-2026-12-26.pdf)
describes the estimates and maps them to the source. This is an asymptotic
theorem for the explicit binary stack model. There is no separate formal
multitape simulation or optimized software implementation in this repository.

## Independent check and reproducibility

[Challenge.lean](Challenge.lean) contains a standalone Mathlib-only specification
of the geometry, weight function, bit encoding, machine and decoder. Its one
intentional proof placeholder is the comparison task. The solution does not
import the challenge. [comparator.json](comparator.json) compares
`MISR.Statement.weighted_misr` with the implementation-independent theorem in
[WeightedComplete.lean](WeightedComplete.lean). The rational-input and exact
selection theorems are audited separately.

In a clean checkout with Lean installed through elan, run the following commands.
The last option requests the standard sandboxed comparison on a supported Linux host.

```bash
sha256sum --check --quiet SHA256SUMS
bash verify.sh --comparator
```

For a focused build of the two theorem modules and the challenge, use

```bash
lake exe cache get $(cat mathimports)
lake build WeightedComplete WeightedRational Challenge
lake comparator
```

Running `bash verify.sh` without that option builds all proof modules and runs
the axiom audits and selected module replays. Local evidence and the exact limits
of the checks on the preparation host are in [PORT.md](PORT.md).
The project is prepared for review. No submission or external registration
has been made.

## Attribution

The proof reuses the [RectangleIndependentSet development by Sándor Kisfaludi-Bak](https://github.com/kbsandor/RectangleIndependentSet/tree/5efe45791efa80dfa1f3fb14acf38370afbe6f3f/Rectangles).
Its theorem `faster_rectangle_time_of_valid` has the exponent 2^O(k log k).
The new proof extends the synchronized segment construction, replaces the
scale in the weighted reduction and computes the new capped width in the
same binary machine model. Upstream Lax 610153 and 263307 sources retain
their licenses under kb and laxdep. New code is Apache-2.0. See [NOTICE](NOTICE)
and [formalization.yaml](formalization.yaml) for source and AI attribution.
