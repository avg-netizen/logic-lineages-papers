# The re-selected reference window (`HeadLiteralWindowRows`) — source map (Fable D2, 28 November 2026)

**Serves.** Paper 16 `lem:arithmetic-accessibility`. One installed window per closed source universe on
which everything `exact_ShapeLiteralWindowRows` (Fable D) exports holds again, and on which three more
programs are visible:

| slot | before (`ShapeLiteralWindowRows`) | now |
| --- | --- | --- |
| root rule checkers | `withBetaLeaf Va U leaves` | `withBetaLeaf Va U (headFrontLeaf leaves)` |
| contextual checker | `lambdaFallback other` | `lambdaFallback (headOther other)` |
| window leaf | `variableFrontWindow Tg (lambdaClipWindow base₀)` | `variableFrontWindow Tg (lambdaClipWindow (atomTypeFront base₀))` |

(syntax leaf unchanged: `variableFrontSyntax tv (selectedValidity V₀)`).

**How it was produced.** `regen_head.py` (this directory) by text substitution from the Shape chain
(untouched; source hashes in `LEDGER.md` and in each generated file's header note). Eight modules
`…Paper16AccessibilityMilestoneHead{Packet,Rules,WindowTargets,WindowProof,TypingTargets,TypingProof,
RowsTargets,RowsProof}V2`. The packet gains three calibration transfers (`exact_HeadFrontLeafFit`,
`exact_HeadOtherFallback`, `exact_TypeFrontCalibrated` twice); the one consumer that takes `leaves`
directly (`exact_OpenJoinedBetaOutcome`) is given `headFrontLeaf leaves`.

**`HeadLiteralWindowRows` asserts** `ShapeLiteralWindowRows` word for word at the new programs — K1, K2,
`CarrierTypingCases`, `GeneralSeedLeast`, `HeaderedSyntaxLeaf V`, `NoGroundLambdaLeaf base`,
`GroundNotLambda A c`, `CarrierShapeCases A c Q`, the reductions from four/three rows and
`∀ P, SubstitutionRows A L₀ U c P → AllTerms A c` — plus three leaf laws:
`StoredTypeLeaf 0 2 base`, `StoredTypeLeaf 1 2 base`, `StoredTypeLeaf 3 1 base` (a positive report of the
window leaf at a free-variable, bound-variable or bottom key is the successor of field 0).

**What the new programs give** (theorems about arbitrary `leaves`, `other`; receipts in the ledger):
`exact_OpenBoundRawStep`, `exact_OpenLambdaRawStepClass` (`…HeadRawStepProofV2`) apply to this window's
`A.raw` after `exact_OpenLiteralAtomicRawUnderlying`-free rewriting by the exported equation
(`selectedJoinedRaw … = guardedRaw (strictDualRaw …)` by definition).

**Not claimed.** `boundStep`, `lambdaStep` (address-level rows: separate targets), any other field of
`SubstitutionRows`, `TypedCarrierComputability`, `AllTerms`. It is a new existential selection: nothing
is asserted about the windows chosen inside `exact_ShapeLiteralWindowRows`.

**Dependency caveat (inherited).** If any module of the Shape chain or the coordinator's packet proof
changes, rerun `regen_shape.py` and then `regen_head.py` into fresh names and re-gate.
