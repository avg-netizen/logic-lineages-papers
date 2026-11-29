# Fable D2 — "visible programs" lane, continuation of Fable D — ledger (append-only)

Round: local Fable-trio continuation, 27 November 2026. Rules: `../BRIEF.md` with its 23:50 addendum
(compiler = `bash verification/remote-thinkpad/tp.sh gate MODULE…` from ROOT). Stamps are `date` output,
local time (UTC−6). Predecessor ledger: `../fableD/LEDGER.md` (five gates, reference window
`exact_ShapeLiteralWindowRows`).

- 01:07 (28 Nov) Session start. Read in full: `../BRIEF.md`, `../fableC/REMAINING-PREMISES.md`
  (version of 01:02), `../fableD/LEDGER.md`, `../fableD/EXPLICIT-RULES-SCOPE.md`,
  `../fableD/CARRIER-SHAPE-SOURCE-MAP.md`, `../fableD/SHAPE-WINDOW-SOURCE-MAP.md`,
  `../fableD/regen_shape.py`, `../fableB3/TYPED-COMPUTABILITY-MAP.md`. Nothing compiled yet.
- 01:12 Root's notice received and read: `../fableC/REMAINING-PREMISES.md` (version of 01:10) section
  "Assigned to the programs lane" — requests 1 (`P.bound := atomSource 1 2`, field 13 `boundStep` as
  stated) and 2 (row 16e `lambdaStep` as stated, class of the reduct only) are step 1 of this lane in
  the form the induction consumes; live list moves to `../fableC2/REMAINING-PREMISES.md` when it exists
  (not yet on disk at this entry). Field 1 `arrowClosed` recorded as a theorem by root.
- 01:40 Step 1, design decision (reasons in `SOURCE-FRONT-SOURCE-MAP.md`): no wrapper around the raw
  program — the coordinator's joined-rules consumers name `guardedRaw (strictDualRaw … leaf other …)` and
  are parametric only in `leaf`, `other`; so the fronts go on the two witnesses (`headFrontLeaf leaves`,
  `headOther other`), the raw slot keeps its shape and the re-selection stays a text substitution. The
  step law then passes through the first tick of the raw machine (templates:
  `exact_OpenLambdaOwnRunCases`, `exact_OpenLambdaTypedRawCases`).
  Targets frozen (definitions only), `LogicLineages/NativeModule/PersistentMarking/`:
  `Paper16AccessibilityMilestoneSourceFrontTargetsV2.lean` sha256
  `36644af39071e31cab506855c4553e2f546fb82e345253db32952744db6f0ae2` (`headTest`, `targetBottomShape`,
  `headFrontLeaf`, `headOther`; `LowSourceRootParts`, `BottomPartTarget`, `BoundNoContext`,
  `HeadFrontLeafFit`, `HeadOtherFallback`, `OpenHeadTest`, `OpenHeadFrontLeafReject`,
  `OpenHeadFrontLeafBottom`, `OpenHeadOtherReject`). Binding from the first passing compile.
  Written, not gated: `…SourceFrontNumericProofV2`, `…SourceFrontOpenProofV2`. Gate 1 launched.
- 01:44 **GATE 1 PASS**, receipt `1795850349424047950-2315040` (every row rc 0; first attempt; ThinkPad;
  log `gate-1.log`; no `sorryAx`). Modules (`…Paper16AccessibilityMilestone…`): `SourceFrontTargetsV2`
  (`36644af3…`, **frozen from here**), `SourceFrontNumericProofV2` (**`exact_LowSourceRootParts`**,
  **`exact_BottomPartTarget`**, **`exact_BoundNoContext`**, **`exact_HeadFrontLeafFit`**,
  **`exact_HeadOtherFallback`**), `SourceFrontOpenProofV2` (**`exact_OpenHeadTest`**,
  **`exact_OpenHeadFrontLeafReject`**, **`exact_OpenHeadFrontLeafBottom`**,
  **`exact_OpenHeadOtherReject`**; supplier `zeroAccepted`). Axioms everywhere `propext`,
  `Classical.choice`, `Quot.sound`. Evidence `SOURCE-FRONT-EVIDENCE.json`. Lane helpers: `g.sh` (gate +
  log extract; full output kept as `gate-N.log`), `evidence.py` (copy of Fable D's).
  Next: the raw-level law (bound source ⇒ bottom-shaped target; lambda source ⇒ bottom-shaped target or
  the coordinator's context case), then the window-leaf type front at tags 1 and 3, then one re-selection.
- 01:27 Clock note: the two stamps "01:40" and "01:44" above were estimates and are wrong; `date` at the
  gate-1 pass was 01:19. From here every stamp is `date` output.
- 01:25 Raw-level targets frozen (definitions only): `…HeadRawStepTargetsV2`, sha256
  `ecd6ee073165744215c662f1a9f5deb4a5a17642acec589a7f6ce73fa27bb956` (`OpenLowRootBottom`,
  `OpenBoundRawStep`, `OpenLambdaRawStepClass`: on `selectedJoinedRaw … (withBetaLeaf Vb U (headFrontLeaf
  leaves)) (lambdaFallback (headOther other))`, i.e. the installed raw slot at fronted witnesses, arbitrary
  `leaves`, `other`). Proof written: `…HeadRawStepProofV2`. Gate 2 launched.
- 01:27 **GATE 2 PASS**, receipt `1795850716573723978-2319655` (every row rc 0; first attempt; ThinkPad;
  log `gate-2.log`; no `sorryAx`): `…HeadRawStepTargetsV2` (`ecd6ee07…`, **frozen from here**),
  `…HeadRawStepProofV2` (sha256 `bce77a9389fa6fd8beb1ca71460f9662f96d19e4a1dab658f8f072388f35a67b`):
  **`exact_OpenLowRootBottom`** (a successful root call at a head-1 or head-2 source has a bottom-shaped
  target), **`exact_OpenBoundRawStep`** (accepted raw step from a head-1 source ⇒ bottom-shaped target,
  plus both endpoint windows), **`exact_OpenLambdaRawStepClass`** (accepted raw step from a head-2 source
  ⇒ target bottom-shaped or head 2, plus both endpoint windows); suppliers `headOneNotAux`,
  `atomicRootUnderlying`, `boundFallbackAbsurd`, `boundNoFallback`. Axioms `propext`, `Classical.choice`,
  `Quot.sound`. Nine legacy modules compiled cold in this gate and passed unchanged
  (`NumberedWindowInternalLiteral{LiveRootSuccess,ChosenSuccessCases,RawSuccessorCases,RawSuccessMotive,
  RawSuccessInduction,OwnRawSuccess,TypedRawSuccess,DirectRootSuccess,RootCallPayload}Proof`). Evidence
  `HEAD-RAW-STEP-EVIDENCE.json`.
  Next: window-leaf type front at tags 1 and 3 (stored type = requested type; needed for
  `storedTypeFits` of the bottom target and for field 4 `shape`), then one re-selection, then the
  address-level rows `boundStep` and `lambdaStep`.
- 01:30 (stamps "01:25"/"01:27" above are within two minutes of `date`.) Window-leaf type front. Targets
  frozen (definitions only; the docstring is the source map): `…TypeFrontWindowTargetsV2`, sha256
  `7adcfc7beb344dd27cfa65f2409d8cb94502f0cf95e3c7b9d2ee3868e44d0f4b` (`typeFront`, `atomTypeFront`,
  `TypeFrontCalibrated`, `StoredTypeLeaf`, `OpenTypeFront`, `TypeFrontKeepsStoredType`,
  `LambdaClipKeepsStoredType`, `VariableFrontKeepsStoredType`, `VariableFrontStoredType`).
  **GATE 3 PASS**, receipt `1795851009852953291-2323178` (every row rc 0; first attempt; ThinkPad; log
  `gate-3.log`; no `sorryAx`): `…TypeFrontWindowTargetsV2` (**frozen from here**),
  `…TypeFrontWindowNumericProofV2` (sha256 `55e93e06…7c24c4`: **`exact_TypeFrontCalibrated`**),
  `…TypeFrontWindowOpenProofV2` (sha256 `a0e84816…d5aa28`: **`exact_OpenTypeFront`**,
  **`exact_TypeFrontKeepsStoredType`**, **`exact_LambdaClipKeepsStoredType`**,
  **`exact_VariableFrontKeepsStoredType`**, **`exact_VariableFrontStoredType`**; suppliers
  `branchZeroTail`, `resultIsField`, `tailValue`, `lambdaClipUnderlying`, `variableValueIsField`).
  Standard axioms. Evidence `TYPE-FRONT-WINDOW-EVIDENCE.json`. Consequence for step 4 of the brief:
  `StoredTypeLeaf 0 2 (variableFrontWindow T base)` holds for the leaf **already installed** on the
  reference window (no re-selection needed for tag 0); tags 1 and 3 need `atomTypeFront` installed.
  Next: one re-selection at `headFrontLeaf leaves`, `headOther other`, `atomTypeFront base₀`.
- 01:32 Re-selection. Generator `regen_head.py` written (dry run inspected by diff against the Shape chain;
  dry texts kept in `dry-head/`) and run once (it refuses to overwrite). Sources (untouched) and their
  sha256 at this generation: `…ShapePacketV2` `ebbb45abfbf3b5365354cad73b6cf298f41fc75e9ac1d9ae1ff2b1f53b8bf66d`,
  `…ShapeRulesV2` `5695f04335614efa9002fe3159fe00a75a1e9366fbb7bf8f17fda1f1b825f2b4`,
  `…ShapeWindowTargetsV2` `94270d73eac46642eb49f3a7828de46171085ef8862490639b2d9a142b4bed04`,
  `…ShapeWindowProofV2` `51936a46f76304a87212c5a1c6e2d2c5bf06d52226ba5edf77214f3ab2a2914e`,
  `…ShapeTypingTargetsV2` `6be062a52432f5f9d5df7af9ffd25437de0b871739298dfadc944ffac75394d1`,
  `…ShapeTypingProofV2` `afccedb799f11c1504bbbfe73f39d09d7054b039dcac65196a6d5024e1222173`,
  `…ShapeRowsTargetsV2` `e8f9bee2148ec2a488a9775dbb2aabc4676e4404e44a27d17ef5c7da0c24efc9`,
  `…ShapeRowsProofV2` `25194601628247bf483a0f563c1646b69633d7bede2a44269456dd0be6a85498`.
  Generated (all under `LogicLineages/NativeModule/PersistentMarking/`, prefix
  `Paper16AccessibilityMilestone`): `HeadPacketV2`, `HeadRulesV2`, `HeadWindowTargetsV2`,
  `HeadWindowProofV2`, `HeadTypingTargetsV2`, `HeadTypingProofV2`, `HeadRowsTargetsV2`,
  `HeadRowsProofV2` (hashes in the next entry). Substitutions: `leaves ↦ headFrontLeaf leaves`,
  `other ↦ headOther other`, `lambdaClipWindow base₀ ↦ lambdaClipWindow (atomTypeFront base₀)`; three
  calibration transfers in the packet; `HeadRowsTargetsV2` adds `StoredTypeLeaf 0 2 / 1 2 / 3 1 base`.
  Gate 4 launched on the eight modules.
- 01:33 **GATE 4 PASS**, receipt `1795851156710059503-2325479` (every row rc 0; first attempt; ThinkPad; log
  `gate-4.log`; no `sorryAx`). Modules (`…Paper16AccessibilityMilestone…`; sha256 of all eight in
  `head-chain-sha256.txt` and in `HEAD-WINDOW-EVIDENCE.json`): `HeadPacketV2`
  (`exact_HeadLambdaJoinedMemoPacketAt`), `HeadRulesV2` (`exact_HeadLambdaJoinedRulesAt`),
  `HeadWindowTargetsV2` (`b67536f5…`, **frozen from here**), `HeadWindowProofV2`
  (`exact_HeadLambdaWindow`, `exact_HeadLiteralWindowWithSeedLeast`), `HeadTypingTargetsV2`
  (`5ee27ba3…`, **frozen from here**), `HeadTypingProofV2` (`exact_HeadLiteralWindowTyping`),
  `HeadRowsTargetsV2` (`889ca7bb6921fc6bbb9837a3cb3654fc17200d08840e5010e4cde2a744899c06`, **frozen from
  here**), `HeadRowsProofV2`: **`exact_HeadLiteralWindowRows : HeadLiteralWindowRows`** — the new
  reference window: everything `exact_ShapeLiteralWindowRows` exports, at `headFrontLeaf leaves`,
  `headOther other`, `atomTypeFront base₀`, plus `StoredTypeLeaf 0 2 / 1 2 / 3 1 base`. Axioms
  `propext`, `Classical.choice`, `Quot.sound`. Evidence `HEAD-WINDOW-EVIDENCE.json`; source map
  `HEAD-WINDOW-SOURCE-MAP.md`. It supersedes `exact_ShapeLiteralWindowRows` as reference window (new
  existential selection). Register unchanged (161/6).
  Next: address-level rows on this window — `boundStep` (field 13) and `lambdaStep` (row 16e).
- 01:38 N4 address level. Targets frozen (definitions only; the docstring is the source map):
  `…BoundStepTargetsV2`, sha256 `c3154c29a49614e8a51583b9e3c8346e36669fb84152a7b6c2989f38b6c3f98b`
  (`BoundStep A c` = field 13 `boundStep` of `SubstitutionRows` at `P.bound := boundSource`;
  `BoundStepOnHeadWindow`: from `A.raw = selectedJoinedRaw … (headFrontLeaf leaves) … (headOther other)`,
  `A.least = guardedLeast (headerLeast L₁)`, `StoredTypeLeaf 3 1 base`). Proof written:
  `…BoundStepProofV2`.
  **GATE 5 FAIL**, receipt `1795851506031606811-2329945`: `…BoundStepTargetsV2` compiled (rc 0);
  `…BoundStepProofV2` one error (line 253: a local hypothesis named `equal` shadowed the equality
  formula `equal`; everything before it elaborated). Failed text kept as
  `../drafts/fableD2/Paper16AccessibilityMilestoneBoundStepProofV2.gate5-failed.lean.txt`. Fix: rename the
  hypothesis (`leastSame`); no statement changed. Gate 6 launched.
- 01:39 **GATE 6 PASS**, receipt `1795851538018259144-2330755` (every row rc 0; second attempt; ThinkPad; log
  `gate-6.log`; no `sorryAx`): `…BoundStepTargetsV2` (`c3154c29…`, compiled rc 0 in gate 5, verified
  cache hit here, **frozen from here**), `…BoundStepProofV2` (sha256
  `722b1b6d4ca52f6adc738de582045d3a21f750522e5d4482e443c97a295c5701`):
  **`exact_BoundStepOnHeadWindow : BoundStepOnHeadWindow`** — field 13 `boundStep` of
  `SubstitutionRows` (at `P.bound := boundSource`) for every installed window with
  `A.raw = selectedJoinedRaw … (withBetaLeaf Vb U (headFrontLeaf leaves)) (lambdaFallback (headOther other))`,
  `A.least = guardedLeast (headerLeast L₁)`, `StoredTypeLeaf 3 1 base`; all three are exported by
  `exact_HeadLiteralWindowRows`. Suppliers: `moveReport`, `headOfLeastSource`, `bottomReports`,
  `bottomKeyType`, `boundDirectBottom`. Axioms `propext`, `Classical.choice`, `Quot.sound`. Evidence
  `BOUND-STEP-EVIDENCE.json`. Peak RSS of the proof row 1.33 GiB (import footprint).
  Next: row 16e `lambdaStep` (same pattern, `exact_OpenLambdaRawStepClass`), then the assembly on the
  reference window.
- 01:43 B6 class part. Targets frozen (definitions only; the docstring is the source map):
  `…LambdaStepTargetsV2`, sha256 `a20b033e215f10acf8b27a21c13870f4f0ecb130b0592525cd94a1147188e71c`
  (`LambdaStep A c` = field `lambdaStep` (16e) of `LambdaInvariantRows` word for word;
  `LambdaStepOnHeadWindow`: hypotheses as `BoundStepOnHeadWindow` plus `CarrierTypingCases A c`).
  **GATE 7 PASS**, receipt `1795851762964565006-2333139` (every row rc 0; first attempt; ThinkPad; log
  `gate-7.log`; no `sorryAx`): `…LambdaStepTargetsV2` (**frozen from here**), `…LambdaStepProofV2`
  (sha256 `6211cee34db223be8849dd5cacd78fd707c82f71e4edfba44adb2ecea89cc168`):
  **`exact_LambdaStepOnHeadWindow : LambdaStepOnHeadWindow`** (suppliers `orCases`, `stepClass`,
  `notNeutralOfLambdaHeader`, `bottomTargetAtom`, `carrierRequestedType`). Axioms `propext`,
  `Classical.choice`, `Quot.sound`. Evidence `LAMBDA-STEP-EVIDENCE.json`.
  Next: assembly on the reference window (one statement: `HeadLiteralWindowRows` + `BoundStep A c` +
  `LambdaStep A c`).
- 01:44 Assembly. Statement generated by `gen_steprows.py` from `…HeadRowsTargetsV2` (sha256
  `889ca7bb…899c06`, untouched): `…HeadStepRowsTargetsV2`, sha256
  `5d16fb1763274416367a1c45b489cff1df06cec5aa444e2b5303c4dc93077154` (`HeadLiteralWindowStepRows` =
  `HeadLiteralWindowRows` + `BoundStep A c` + `LambdaStep A c` for every `c`).
  **GATE 8 PASS**, receipt `1795851837203117816-2334136` (every row rc 0; first attempt; ThinkPad; log
  `gate-8.log`; no `sorryAx`): `…HeadStepRowsTargetsV2` (**frozen from here**),
  `…HeadStepRowsProofV2` (sha256 `74995a474dc7ebfc69debaeca1aa43457775ac22198532b0581cfeb7108c7175`):
  **`exact_HeadLiteralWindowStepRows : HeadLiteralWindowStepRows`** — on the reference window of
  `exact_HeadLiteralWindowRows`: field 13 `boundStep` (at `P.bound := boundSource`) and row 16e
  `lambdaStep` are theorems. Axioms `propext`, `Classical.choice`, `Quot.sound`. Evidence
  `HEAD-STEP-ROWS-EVIDENCE.json`. **Step 1 of the brief (requests 1 and 2 of the live list) is done.**
