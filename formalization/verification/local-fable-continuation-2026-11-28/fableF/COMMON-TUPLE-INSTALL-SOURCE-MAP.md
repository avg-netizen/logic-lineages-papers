# Common tuple, layer 0: typed-context installation at arbitrary calibrated programs

Frozen target module: `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneCommonTupleInstallTargetsV1.lean`
(`TypedContextPacket`, `TypedContextInstallation`).

**Serves.** Paper 16 `lem:arithmetic-accessibility` (pending), through the compiled skeleton
`OpenRows A L₀ U c P Q N bt → AllTerms A c`. It is the first layer of the ONE installed tuple on which
the seven residual `OpenRows` fields must hold (`three-sol-continuation-2026-11-28/root/FINAL-WINDOW-INTEGRATION.md`,
"Replace the context guard with typedContextGuard TV before rebuilding the presentation"; recipe step 1 and 5
of `sol_structure/FINAL-WITNESS-RECIPE.md`).

**What it says.** From the original paired covered tuple (`exact_ConcretePairedCoveredTypedAuxTuple`) one
type guard `tv` and one leaf family `oldLeaf` are fixed (with `ActualTypeGuard tv` and the original
`LeafFit` of `leafAtAuxiliary oldLeaf`). Then for every window `W`, least `L`, raw `raw` with the three
original numerical calibrations (`ActualPackedWindow`, `ActualLeastCalibration`, `ActualRawCalibration`)
there is an installed window `A` with, as literal equations,
`A.typeGuard = tv`, `A.contextGuard = typedContextGuard tv`, `A.raw = raw`, `A.least = L`,
`A.scalar = finiteScalar (addressScalar (typedContextGuard tv) tv W L) (finiteCodes (sourceWindow K))`,
`A.application = applicationCore L`, `A.probes.applicationGuard = applicationGuard A.scalar A.least`.

**Why generic in `raw`.** The final raw program is a constructor-guard extension of the selected strict
dual raw (lane G's `guardedHeadRules` / `selectRaw` / `statRaw`); the scalar does not read the raw program,
so constructor programs that read the scalar and the least can be chosen before the raw program. Earlier
selections (`exact_BoundSyntaxFrontPacket`) fixed the raw shape inside the packet.

**Assumed.** Nothing beyond `DecisionSourceUniverse.Closed K` and the three calibrations of the supplied
programs. Calibrations are used only as the original reinstallation theorems use them (to rebuild the
source body), never as an open-term law.

**Not claimed.** No `OpenRows` field; no joined rule; no calibration of any particular program; nothing
about the constructor guards. The proof route is the reinstallation chain of
`…RawDepthChildBoundSyntaxFrontSelectionProofV1.exact_BoundSyntaxFrontPacket` with one added first step
(`exact_ReinstallTypedContextGuard`, receipt 1795868764457698212-2573725) and the generic
`exact_ReinstallLiteralDirectCarrier` in place of the atomic-raw packet wrapper.

## Second form (`…CommonTupleInstallTargetsV2`), 28 November, after lane G's request

Same paper statement, same assumptions, same non-claims. The only change: the probe inputs `placed` of the
installed window are existentially chosen after `W` and `L` and **before** `raw`, with
`placed.applicationGuard = applicationGuard i L`, and every installed window has `A.probes = placed`.
Reason: lane G's raw extension `constructorExt … H …` contains `H = chosenH A.probes (sourceWindow K)`; with V1's
order (`raw` given, then `A`) the equation `A.raw = ext rawOld` would be a fixed-point equation. V1 stays on disk
and checked; V2 implies V1's statement. Proof: the same chain, with `placed := frontendInputs i L (frontendInputs
oldI L v)` introduced before the raw reinstallation.
