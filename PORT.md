# Source and verification record

The project uses Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc)
and Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679. The root manifest
retains the public Git revisions. For the local checks the compiler used
source snapshots of these revisions, a Mathlib cache and previously compiled
dependencies. The target imports were also checked via Lake with local
package path overrides. This was an incremental build.

## Composition

* The earlier dissection package supplies 245 integration modules, the local
  round package and the original segment proof. The 1,130 previous proof
  and definition files are unchanged. The weighted project replaces the
  independent challenge and extends the axiom audit.
* The implementation includes 922 modules from Kisfaludi-Bak's
  RectangleIndependentSet at 5efe45791efa80dfa1f3fb14acf38370afbe6f3f.
  Each is ported to Lean's module system with public imports and an
  exposed public section. [upstream.patch](evidence/upstream.patch)
  records edits after stripping this common transformation. The new
  additions include one redundant tactic removal and exposing the copy
  helper. The disjoint constructor branches in BitDecoder and BitStacks
  are reordered in both proof and challenge. This prevents matcher
  caching from generating different names across module boundaries.
  The same decoder and interpreter correctness proofs compile.
* The project also includes the weighted set definitions from Lax 263307.
  The supplied manifest under kb describes the original 4.33.0 sources.
  The root toolchain and manifest control this build.
* Seven new top-level modules connect the proof and the algorithm. The
  explicit header bound is in WeightedTime. Theorems used to abstract
  over the width for elaboration are specialized to the proved width.
  No width, dissection or cost hypothesis remains in either public PTAS.
  The preparation code used the label “Improved Accuracy Dependence for
  Maximum-Weight Independent Set of Rectangles” as a working title.

## Checks on 26 December 2026

[summary.log](evidence/summary.log) records the audits. The Lean checker
replayed the seven weighted modules and four interface modules against
their imports. [public.log](evidence/public.log) shows the statement types.
The 994 integration checks and 2,033 local project checks allow only
propext, Classical.choice and Quot.sound. Counts refer to queries, not
a count of the distinct declarations in the transitive closure.

The Mathlib-only comparison file contains exactly one intentional placeholder
for the theorem under review. Its exported type was compared with the
proof. The standard Lake Comparator sandbox could not start on this host.
Both the ordinary attempt and the sandboxed attempt with exports have logs.
The latter records a network namespace failure before the kernel could run.

A supplementary local comparison using the Lean 4.35.0 exports and
Comparator's default Lean kernel **passed** with the internal sandbox
disabled. This gives a check on the local exports. It does not authenticate
a remote repository, run Palomar's independent review, or replace the
standard sandboxed comparison. The exact export digests and command
inputs are included. All verification logs concern local work.
