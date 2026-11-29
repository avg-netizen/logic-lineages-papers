# D1, the shape split of carriers — source map (Fable D, 28 November 2026)

**Serves.** Paper 16 `lem:arithmetic-accessibility` (`sections/ordinals.tex`, lemma near line 79; the
closing "structural induction" of its proof splits on the form of the term). Map row D1
(`../fableB3/TYPED-COMPUTABILITY-MAP.md`), round-6 M9 root part. In Fable C's bundle
(`../fableC/REMAINING-PREMISES.md`) it is the case analysis underneath field 4 `shape` of
`SubstitutionRows`; it does not by itself give that field (see "Relation to `shape`").

**Frozen statements** (`…Paper16AccessibilityMilestoneCarrierShapeTargetsV2`): `HeaderedSyntaxLeaf V`
(property of a syntax program), `shapeFrontSyntax`, `ShapeFrontSyntaxCalibrated`, `OpenShapeFrontSyntax`,
`UnitAuxSyntaxHeaders`, `CarrierShapeCases A c Q`, `CarrierShapeCasesOnJoinedWindow`.

**Design.** No new program text: the dispatch front is the legacy
`NumberedWindowInternalCoverSelectedValidityTargets.selectedValidity V₀ = conjunction V₀ (headerAny layout)`
(calibration and open law already accepted there). It is placed *under* Fable B2's free-variable front,
`shapeFrontSyntax TV V₀ = variableFrontSyntax TV (selectedValidity V₀)`, so that K1
(`FreshCarrierOnFrontWindow`, stated for an arbitrary inner leaf) is re-closed by instantiation.

**Assumed** by `CarrierShapeCasesOnJoinedWindow`: the installed scalar equation (exported by every window
selection of this round) and `HeaderedSyntaxLeaf V` for the window's syntax leaf. **Delivered** per case
`(tag, arity) ∈ layout`: the address report `(ctx, ty, k)` of the carrier, the joined window report and
the self-least report at those fields, the header report `headerAt tag arity k`, the ordered field
reports (`Reports … k cellTail fields`, `fields.length = arity`) and the packing equation
`k = rawCons (numeral tag) (packedBody fields)`.

**Not claimed.** Anything about the fields (their types, child addresses: D2); the window of
`FrontLiteralWindowRows` (re-selection needed).

**Relation to `SubstitutionRows.shape`.** `shape` asks, for a typed carrier of depth `n+1`: free variable
(`atom freeSource q`) / bottom (`atom bottomSource q`) / `atom P.bound q` / `atom P.head q` / non-neutral
only at an arrow type / accepted application of typed carriers of depth `n`. From D1:

| tag | `shape` branch | what D1 gives | still missing |
| --- | --- | --- | --- |
| 0 | `atom freeSource q` | header `(0,2)` on the least representative | `storedTypeFits` (stored type = field 0): from the variable front of the window leaf (visible) — unwritten |
| 3 | `atom bottomSource q` | header `(3,1)` | `storedTypeFits`: window leaf at tag 3 is opaque; the legacy type-leaf front (`fittedWindowBase`) would make it visible |
| 1 | `atom P.bound q` | header `(1,2)`: holds outright for `P.bound := conjunction addressGood (applyUnary (header 1 2) rawLeast)` | nothing if `P.bound` is that recognizer; `storedTypeFits` if it is `atomSource 1 2` |
| 4, 5 | `atom P.head q` | headers `(4,2)`, `(5,5)` | a recognizer that is the disjunction of the two headers (program to be fixed by whoever supplies `P`) |
| 2 | non-neutral, only at arrow types | header `(2,2)`, hence raw header 2, hence the neutral test fails; ground type excluded by `exact_GroundNotLambdaOnJoinedWindow` | the two-line composition |
| 6 | accepted application of typed carriers of depth `n` | header `(6,4)` and the four fields | D2 for auxiliary rows (child windows from the parent's), D3 (class coherence of the application guard), and the `depth` program |
