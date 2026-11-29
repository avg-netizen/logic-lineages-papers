# Fable G ledger — constructor rows (`instHead`, `constructorStep`), 28 November 2026

Append-only. Clock times from `date` (UTC−6).

- 16:13 Lane directory created. Read BRIEF, three-sol HANDOFF, FINAL-WINDOW-INTEGRATION, sol_constructor
  FINAL-A-CONSTRUCTION / TYPED-CONSTRUCTOR-EVIDENCE / source maps, sol_rawloop_v2 SOURCE-MAP, and the frozen
  field statements in `…OpenRowsTargetsV2`. No Lean run yet. Next: receipt index (script in this directory),
  then STATE.md.
- 16:33 `receipt_index.py` built (1735 Paper16 modules indexed from `build-reports/`); `modules_status.txt`:
  constructor families 367 confirmed / 56 not (all superseded versions except
  `…ConstructorRuleRowsStatRawCalibrationProofV1` and `…ConstructorCoordinatesExchangeTagProofV1`, never passed).
- 16:33 `STATE.md` written (before any Lean). First closable case: the window-level opening of a typed
  direct edge plus the assembly of `constructorStep` from the neutral lemma and the five checked roots.
- 16:33 Target written and gated alone: `…ConstructorStepRawCasesTargetsV1`, receipt
  `1795905155054405763-3500063` PASS (rc 0). FROZEN at sha256 `85f3564d72e676bc0730a876cb1602111b721307c83466e0906a44ce8929514d`.
  Source map `RAW-CASES-SOURCE-MAP.md`. Hypotheses relied on (for F): `CarrierTypingCases A c`,
  `JoinedAt`, `CarrierShapeCases A c win`, `CarrierDownward A c`, `Closed K`, and the structure
  `ConstructorInstallation A P Q C W₀ oldRaw extrasFuel` (six program equations).
- 16:33 Gate `1795905201965338369-3500922`: `…ConstructorStepRawCasesSupportV1` PASS,
  `…ConstructorStepRawCasesEdgeProofV1` PASS (`exact_TypedDirectEdgeOpen`: propext, Classical.choice, Quot.sound),
  `…ConstructorStepRawCasesProofV1` FAIL (rc 1): `OpenRows` privately imported but used in the public signature of
  `constructorStepIsField`; the three assembly theorems elaborated. Failed source kept in
  `drafts/fableG/`. Repair: make that one import public.
- 16:34 Gate `1795905250006697492-3501810`: `…ConstructorStepRawCasesProofV1` PASS (rc 0).
  `exact_ConstructorReductCasesFromRawCases`, `exact_FiveRootsCaseOnInstalledRaw`,
  `exact_ConstructorStepOnInstalledRaw`, `constructorStepIsField`: propext, Classical.choice, Quot.sound each.
  Receipt rows re-read: rc 0 and source sha equal to disk for all four modules. Evidence `RAW-CASES-EVIDENCE.json`.
  Result: `constructorStep` (field body) ⇐ `ConstructorInstallation` + {`RawDispatch`, `AbstractionRootCase`,
  `BottomRootCase`, `ContextualCase`}. Internal conditional statement; NOT counted as a field.
- 16:38 Second target written: `…ConstructorStepInstallationTargetsV1` (the installation equations are satisfiable in
  the prescribed order: raw program from the path-independent `selectedConstructors … (constantZero 2)`, then
  `Q.below` from the final path). Gate `1795905407075390228-3503936`: Targets PASS, FROZEN at sha256
  `d4ac32e27b3e27716fd2d54e5e0107db473d9ed009dda2d360c29e8b4872fb9e`; `…ConstructorStepInstallationProofV1` FAIL (rc 1): one `rfl` over the whole raw program does not
  elaborate, because `selectBranches`/`selectCopyChecks` recurse over abstract lists; the `rfl`s for `Q.base`, `Q.extras`,
  `Q.below` and both stack equations elaborated. Failed source kept in `drafts/fableG/`. Repair: list inductions.
- 16:39 Gate `1795905532617867237-3506183`: `…ConstructorStepInstallationProofV1` PASS (rc 0).
  `exact_FiveRootRawIgnoresBelow`, `exact_SelectedStackEquations`, `exact_AdmittedStackEquations`,
  `exact_SelectedConstructorsInstallation`: propext, Classical.choice, Quot.sound each. Receipt rows re-read
  (rc 0, sha equal to disk). Evidence `INSTALLATION-EVIDENCE.json`, source map `INSTALLATION-SOURCE-MAP.md`.
  Finding for F: the Stat consumer fixes `baseFuel = statPairFuel C (fixed S K) K`.
- 16:43 Read `../fableF/COMMON-TUPLE-INTERFACE.md` v1. F fixes `A.raw = ext rawOld` with `ext` owned by this lane
  and asks for erase / non-constructor introduction / calibration of `ext`. Third target written:
  `…ConstructorStepExtTargetsV1` (program-level `constructorExt`, no installed window among its arguments).
- 16:43 Gate `1795905741292927412-3509127`: `…ConstructorStepExtTargetsV1` PASS — FROZEN at sha256
  `1270ef30618cf00b0e9ba05da490f19e6e0393c0692e96002294c9f11ace1118`; `…ConstructorStepExtProofV1` PASS (rc 0), first compile.
  `exact_ExtIsFiveRootRaw`, `exact_ExtErase`, `exact_ExtIntroAwayFromRoots`, `exact_ExtIntroNonRoot`,
  `exact_ExtIntroOtherRoot`: propext, Classical.choice, Quot.sound each. Rows re-read. Evidence `EXT-EVIDENCE.json`,
  source map `EXT-SOURCE-MAP.md`. Calibration of the composite NOT done (named in the source map).
- 16:44 `STATE.md` §4 updated with the three gated packets and the ordered next list.
