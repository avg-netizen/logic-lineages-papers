# Common tuple, layer 1: calibrations and raw-free open laws of the lexical programs

Frozen target module: `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneCommonTupleLexicalFitsTargetsV1.lean` (`LexicalFits`).

**Serves.** Paper 16 `lem:arithmetic-accessibility` (pending) through `OpenRows … → AllTerms`; it supplies the
hypotheses of layer 0 (`TypedContextInstallation`) for the window and least programs of the common tuple
(`FINAL-WITNESS-RECIPE.md` steps 1–4) and the raw-free premises shared by the row suppliers.

**What it says.** At `s = fixed S K`, closed `K`, for every `TV` with `ActualTypeGuard TV` and `HV` with
`HeadSyntaxFit HV` there are `F Decl DA R` (those of `exact_SelectedLexicalIntrinsicSeed`) with the declaration
and annotation fits, such that for every calibrated measure fallback and every calibrated term exchange `X`:
`ActualRawSyntax Va`, `InstanceFit U`, `ActualPackedWindow s Q`, `ActualLeastCalibration s L`, the packed-window
calibrations of `coveredMemoWindow C s base Tg Va` and `strictSealedWindow C s base Tg`, `CanReverse Base`,
`WindowEndpoints Q E`, `Preserves E (packedLeastOn C E s)`, `MemoSelectedReports C s Base`,
`OpenRankTypeGuards (sourceWindow K) Tg TV`, and `FreshRawInstance Q U`, all on the literal expressions
`base = coherentBase (lexicalFormer …) (lexicalBase Pl)`, `V = zeroShiftSyntax Pl.syntaxGuard TV`,
`Va = unitAuxSyntax V TV`, `baseM = namedMeasureBase (actualTermMeasure fallback)`,
`Q = joinedAuxiliaryWindow s base Tg V TV baseM`, `Base = joinedBiAuxBase s X base Tg V TV baseM`,
`L = memoFilteredLeast C Base s`, `U = matrixBetaAt Va (matrixShiftHit Va)`.

**Assumed.** `Closed K`; calibration of `TV`, `HV`, `fallback`, `X`. `X` is deliberately a parameter (open point B).

**Not claimed.** No `OpenRows` field, no installed window, no raw calibration, no choice of `X`, no existence of
`HV`. The calibrations are inputs of the installation layer only.

**Route.** The calibration chain of `exact_BoundSyntaxFrontPacket` (legacy cover / sealed window / covered memo /
joined window / typed memo / packed least / decorators, and `exact_OpenTypedMemoLeastLaws`), with the base,
syntax, type, measure and instance fits replaced by the checked fits of the lexical programs
(list in `STATE.md` §1.1), and `exact_OpenLexicalMeasuredFresh` for the last conjunct.
