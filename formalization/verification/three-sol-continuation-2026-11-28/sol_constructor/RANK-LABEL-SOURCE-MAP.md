# Constructor head rank and labels

`ordinals.tex`, (L) and its first proof paragraph, specify finite induction on
head classes and natural induction on a finite label followed by the ω case.
The program tuple fields and three exact row signatures are frozen in
`Paper16AccessibilityMilestoneConstructorInductionTargetsV2.lean`. The target
names `rankTotal`, `labelCases` and `labelZero` repeat their binder and formula
text. The new target provides these fields for explicit selections of
`P.head`, `Q.rank`, `Q.label` and `Q.omega` on any installed window, including
the window of `exact_HeadLiteralWindowOpenRows`.

The original term codec gives ordinary and numbered raw constructors as
headers (4,2) and (5,5). In both nodes field 0 is the head code. In a numbered
node field 2 is the finite label. The address coordinate `rawLeast` is the
original address's third field. The rank table uses the window head constants
from `NumberedWindowArithmeticScalarTargets.fixed` and the same
`NumberedWindowCopyAlgorithm.rank` used by the copy rule. The inherited
`NumberedWindowArithmeticCopyRankProof.rankExact` identifies this numeric
rank with `Spine.classRank`. The finite table has an explicit zero default
and bound, so open-term totality can proceed without requiring a separate
numeric-to-open head-admission lemma. `ordinaryHeader` detects ω;
`constructorLabel` requires the numbered header and tests the stored label
with `ltTest`.

`HeadFromHeader` targets the common interface used by constructor rows and
the structural shape split. It consumes the original least-coordinate report
and either exact header bit, giving `atom constructorHead x` internally.

Frozen source and target digests are in `RANK-LABEL-SHA256SUMS`. The argument
multisets, strict comparison and constructor step are later suppliers.
