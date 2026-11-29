# Source-head fronts on `leaves` and `other` — source map (Fable D2, 28 November 2026)

**Serves.** Paper 16 `lem:arithmetic-accessibility`. Map rows N4 `BoundStep` and B6
`LambdaStepInversion` (`../fableB3/TYPED-COMPUTABILITY-MAP.md`); in the live list
(`../fableC/REMAINING-PREMISES.md`, section "Assigned to the programs lane") requests 1 and 2: field 13
`boundStep` of `SubstitutionRows` (with `P.bound := atomSource 1 2`) and row 16e `lambdaStep` of
`LambdaInvariantRows`.

**Decision on the raw slot (asked by the brief).** No wrapper is put around the installed raw program.
Reason, from the sources: the consumers of the joined rules (`exact_OpenJoinedForwardRule`,
`exact_OpenJoinedMemoInversion`, `exact_OpenJoinedBetaOutcome`, `exact_LiteralNeutralFromApplications`,
as called in `…ShapeRulesV2`) are stated for `guardedRaw (strictDualRaw C s leaf other base base Tg Va Tg)`
with **arbitrary** `leaf` and `other`. A wrapper inside or outside `guardedRaw` changes that term, hence
the derivation body `sourceBody data c`, and every one of those coordinator proofs would have to be
re-proved; a wrapper cannot avoid it. Fronts on the two existence witnesses themselves —
`leaves ↦ headFrontLeaf leaves`, `other ↦ headOther other` — keep the raw slot's shape, and the
re-selection is the text substitution of `regen_shape.py` again (packet: two more calibration transfers).
The price: the step law is not read off one top-level branch; it goes through the first tick of the
raw machine, for which the coordinator's lambda-source analysis is the template
(`NWILLambdaOwnRunCasesProof.exact_OpenLambdaOwnRunCases`, `NWILLambdaTypedRawCasesProof`).

**The four missing statements of `../fableD/EXPLICIT-RULES-SCOPE.md` §4, as frozen here**
(`…Paper16AccessibilityMilestoneSourceFrontTargetsV2`):

| §4 item | Frozen statement(s) | Changed how |
| --- | --- | --- |
| 1 numeric (tag-1 analogue of `ExactConcreteAtomicRawStep`) | `LowSourceRootParts` (rules 0–5 reject a source with head cell 1 or 2), `BottomPartTarget` (the bottom rule's target is a bottom node), `BoundNoContext` (no context frame at head cell 1) | stated per component (root parts / fallback value) instead of for the whole `step`, because the fronts sit on the components; the type of the bottom is **not** claimed here |
| 2 calibration of the wrapper | `HeadFrontLeafFit` (`LeafFit` preserved), `HeadOtherFallback` (`ActualFallback` preserved) | two wrappers instead of one |
| 3 open laws | `OpenHeadTest`, `OpenHeadFrontLeafReject`, `OpenHeadFrontLeafBottom`, `OpenHeadOtherReject` (tape level); the raw-level and address-level laws are separate targets (`…BoundRawStep…`, see ledger) | — |
| 4 reinstall of the raw slot | the generated re-selection (`…HeadPacketV2` etc., see ledger) | text substitution, no restated reinstall lemma |

**Assumed.** Nothing beyond the calibrations named in each statement.

**Not claimed.** Any statement about the installed window; the stored type of the bottom target (needs
the window leaf visible at tag 3: separate front, same re-selection); the content of any rule
(H1, B8); the body step of B6.
