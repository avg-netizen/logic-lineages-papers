# Explicit raw-code depth

Target: `Paper16AccessibilityMilestoneRawDepthTargetsV3` (frozen before its proof construction,
SHA-256 `7af9060b9feb911d13772d1609a68e8414bce1acae52748a1f1281cf574d1e96`).
V2 is preserved: its first gate found the missing `PositiveArithmeticOperators` namespace
opening. V3 adds that opening and preserves every program and proposition. Its three theorems
passed the native gate in receipt `1795852576304694477-2343314` with standard axioms only.
This supplies fields 2–3 (`depthZero`, `depthTotal`) of the current accessibility induction,
as listed in `local-fable-trio-2026-11-27/fableC2/REMAINING-PREMISES.md`. The manuscript uses
structural induction under computable substitution (`ordinals.tex`, end of arithmetic
accessibility). A natural raw-code bound is the induction skeleton's proposed implementation.

The program reads the original address's third field using the existing explicit `rawLeast`
program, then runs the actual primitive-recursive strict-less-than test against its first input.
No semantic value, fresh primitive, opaque realized leaf or new axiom is used. Internal program
totality supplies the raw coordinate; its successor is a positive bound. Strict order excludes
acceptance at bound zero.

`DepthRows` copies exactly the two named fields from the existing `OpenRows`. The proof also
states totality for every input, which implies the carrier-restricted field. Other stack programs
remain parameters. No claim is made about the recursive child bounds, a complete stack-program
selection, the remaining open rows or arithmetic accessibility. In particular the application,
lambda and constructor branches must still show their actual least child coordinates are smaller
than the parent's least raw coordinate; this source correspondence is not supplied by totality.
