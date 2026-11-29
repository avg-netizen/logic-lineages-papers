# Common tuple, layer 2a: the raw-free part of the tuple

Frozen target module: `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneCommonTupleRawFreeTargetsV1.lean` (`RawFreeTuple`).

**Serves.** Paper 16 `lem:arithmetic-accessibility` (pending) through `OpenRows … → AllTerms`. It is the part of
the ONE installed tuple (`FINAL-WINDOW-INTEGRATION.md`, `FINAL-WITNESS-RECIPE.md` steps 1–4) that is independent of
the raw program, and therefore independent of the constructor guards that lane G adds to it.

**What it says.** For closed `K` one choice of `tv HV F Decl DA R fallback oldLeaf` (with their fits) such that for
every calibrated exchange `X`: all conjuncts of layer 1 (`LexicalFits`) on the literal lexical expressions, plus
`HeaderedSyntaxLeaf V`, `NoGroundLambdaLeaf base`, `StoredTypeLeaf 0 2 / 1 2 / 3 1 base` for
`base = coherentBase former base₀`; and for every calibrated `raw` an installed window `A` with the seven
equations of layer 0 at `W = Q`, `L = memoFilteredLeast C Base s`, on which for every `c`:
`CarrierShapeCases A c Q`, `GroundNotLambda A c`, `GeneralSeedLeast A c`, `FreshSeedLeast A c` (K2).

**Assumed.** `Closed K` only. `X` and `raw` are universally quantified over calibrated programs.

**Not claimed.** No `OpenRows` field. Nothing that reads the raw program: not `JoinedAt`, `CarrierTypingCases`,
`BoundStep`, `LambdaStep`, the beta rows. Not the fresh-carrier row K1 (its checked supplier is for the
uncoherent base). No choice of `X`.

**Route.** `exact_TypedContextInstallation` (layer 0) at the programs calibrated by `exact_LexicalFits` (layer 1);
`HV` from `NumberedWindowSyntaxProgramProof.headProgram`; measure fallback from `exact_SelectedFactoredCover`; leaf
laws of `former` as in `…RawDepthChildBoundSyntaxFrontOpenRowsProofV1` (with the lambda-formation base as the
inner leaf), carried through `coherentBase` by `exact_OpenCoherentBase`; the four rows by the generic joined-window
suppliers `exact_CarrierShapeCasesOnJoinedWindow`, `exact_GroundNotLambdaOnJoinedWindow`,
`exact_GeneralSeedLeastOnJoinedWindow`, `exact_SeedLeastOnJoinedWindow`.

## Second form (`…CommonTupleRawFreeTargetsV2`), 28 November, after lane G's request

Same content as V1 with the quantifier order of `…CommonTupleInstallTargetsV2`: `∃ placed` (with its
application-guard equation) before `∀ raw`, and `A.probes = placed` among the exported equations. V1 stays on disk
and checked. Nothing else changes; in particular still no statement that reads the raw program.
