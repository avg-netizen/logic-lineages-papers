# Fable F — state of the common tuple and of the structure/beta rows

Written 28 November 2026, first version after gate 2 of this lane; kept true as the lane proceeds (§7 is
updated after each gate; the ledger has every receipt). Module names drop the prefix
`LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestone` (written `…`); legacy modules
are named in full.

**How a claim was confirmed.** `receipt_index.py` (this directory) reads every receipt JSON in
`build-reports/` and marks a module OK when some receipt has its row at `returncode 0` with
`source_sha256` equal to the sha256 of the file on disk now (`rc.py REGEX` looks a module up). Of 1946
`Paper16…` modules 1694 are OK; the 252 others are superseded versions or drafts. Every supplier cited
below with a receipt id was looked up this way. Statements were read from the Targets modules; two
read-only sub-agents surveyed ~90 Targets modules for hypotheses and conclusions, and their module/theorem
names were spot-checked against the index (all cited ones OK). "Chain" paragraphs are inferences from
statements, not compiled derivations.

## 0. Summary

* None of my five fields has a theorem on disk whose conclusion is the field body, for any stack program,
  even conditionally. The bodies occur only as structure fields that are passed through
  (`OpenRows`, `SubstitutionRows`, `LambdaInvariantRows`, `RemainingRows` V1–V10).
* The common tuple did not exist in any form. No installed window was ever built with the typed context
  guard, with the lexical/coherent window, with `U = matrixBetaAt …`, or with a constructor-guarded raw
  program. The 23-field selection (`…FiniteAddressedProofV2`, receipt `1795871691454856271-2638109`) is on
  the older programs (`finiteResultBase` base, `validatedStack`, opaque singleton seed, existential `cv`).
* Layer 0 of the tuple is now checked (this lane, receipt `1795904886029527881-3497075`): installation with
  `typedContextGuard tv` for **arbitrary** calibrated window, least and raw programs.
* Three structural obstacles stand between the checked suppliers and ONE tuple; they are not recorded in
  the earlier handoffs as such (§2): **A** every raw-reading supplier is stated for the literal raw
  `guardedRaw (strictDualRaw …)`, while the constructor rows need constructor-guard wrappers around it;
  **B** the class-transport suppliers and the lambda/bound-exchange suppliers are stated for two different
  exchange programs inside `Base`; **C** `pushBound` and the fresh-carrier row K1 are stated for a base
  without the outer `coherentBase`.
* First thing that can be closed: `variableTarget`, on the tuple with the unwrapped raw program (§3.1): its
  only non-generic premise, `FreshRawInstance Q U`, is checked for exactly the tuple's `Q` and `U`
  (the handoffs still list "arbitrary earlier-child singleton preservation" as open for this row; that was
  closed by receipt `1795898773141146357-3407034` / `1795898983790283818-3410551`). What it still needs is the
  tuple itself with `CarrierShapeCases` (raw-free) and the raw equation — i.e. layers 1–2 below, and for the
  final wrapped raw program obstacle A.

## 1. The common tuple

Target expressions: `COMMON-TUPLE-INTERFACE.md` §2–§3 (kept current there, not repeated here).

| Layer | Content | Status |
|---|---|---|
| 0 | Installed window with `A.contextGuard = typedContextGuard tv`, `A.scalar = finiteScalar (addressScalar cv tv W L) …`, `A.raw = raw`, `A.least = L` for arbitrary calibrated `W L raw` | **checked**: `…CommonTupleInstallProofV1.exact_TypedContextInstallation`, `1795904886029527881-3497075` |
| 1 | Numerical calibrations of the lexical window `Q`, least `L`, `Va`, `U`, the two packed windows of the strict dual raw checker; open memo laws (`CanReverse`, `WindowEndpoints`, `Preserves`, `MemoSelectedReports`, `OpenRankTypeGuards`) for arbitrary exchange `X`; `FreshRawInstance Q U` | target frozen (`…CommonTupleLexicalFitsTargetsV1`), proof in progress; every ingredient is a checked theorem (list in §1.1) |
| 2 | The tuple with `ext = id` (raw `= rawOld`): joined rules, typing, steps, the 23 fields re-closed, `variableTarget` | not started; needs K1 and `pushBound` at the coherent base (obstacle C) |
| 3 | The same with the constructor-guarded raw program | blocked by obstacle A |

### 1.1 Ingredients for layer 1 (all OK in the index)

`exact_SelectedLexicalIntrinsicSeed` (`…BetaInstanceTransportLexicalSeedSelectionProofV3`, `…3410551`) ·
`exact_FiniteTypeProgramFit` (`…StructuralStackCoherentTypeNumericProofV1`) · `exact_BottomFrontWindowCalibrated`
(`…StructuralStackBottomFrontNumericProofV2`) · `exact_NullaryHeadBaseCalibrated`
(`…StructuralStackNullaryFrontNumericProofV1`) · `exact_FormedResultBaseFit`
(`…BetaTargetProgramFormedWindowNumericProofV1`) · `exact_CoherentBaseFit`
(`…BetaInstanceTransportLexicalCoherenceProofV1`) · `exact_MatrixZeroShiftGuardFit`
(`…BetaInstanceTransportMatrixZeroShiftNumericProofV1`) · `exact_ConstructorMeasureColumns`
(`…ConstructorCoordinatesMeasureNumericProofV1`) · `exact_MatrixShiftFits` (`…MatrixShiftFitProofV2`) ·
`exact_InstalledMatrixFits` (`…InstalledMatrixFitProofV1`) · `exact_OpenLexicalMeasuredFresh`
(`…BetaTargetProgramLexicalMeasuredFreshProofV1`) + `exact_FixedHeadResultGrammar` · and the legacy chain used
by `exact_BoundSyntaxFrontPacket` (cover, sealed window, covered memo, joined window, whole typed memo, packed
least, decorators, `exact_OpenTypedMemoLeastLaws`), which is generic in `base`, `V`, `T`, measure and exchange.

Not on disk: a program `HV` with `HeadSyntaxFit HV` (the selections take it as a hypothesis). It needs one
`GorbowPRProgram.Proof.unaryCorrespondence` application to a `Primrec` proof of
`fun f => (NumberedWindowSyntaxAlgorithm.headBit f).toNat`; not yet written.

### 1.2 Which of the 23 supplied fields re-close on the new tuple by instantiation

Suppliers as used by `…SelectedProgramsProofV10` / `…FiniteAddressedProofV2` / `…RawDepthChildBoundSyntaxFrontOpenRowsProofV1`.

| Field(s) / prerequisite | Supplier | Re-closes by instantiation? |
|---|---|---|
| `boundRecognizer`, `depthZero`, `depthTotal` | `rfl`; `exact_RawStackDepthRows` (stack with `rfl` depth) | yes (`admittedStack` copies `validatedStack`'s depth/bound) |
| `instFree`, `instBottom`, `instEmpty`, `emptyBound` | `exact_AdmittedStackBoundary` (`…StructuralStackAdmittedProofV1`, `…3067126`), any `A`, seed | yes |
| `rankTotal`, `labelCases`, `labelZero`, `baseTotal`, `extrasTotal`, `belowFinite`, `belowOmega` | constructor-coordinate rows, any `A` with `rfl` program equations | yes |
| `baseAccessible`, `extrasAccessible` | `exact_ConstructorBagAccessRowsAt`, needs `JoinedAt`, `CarrierTypingCases` | yes once those two hold (A) |
| `shape` | `exact_ConcreteRawDepthShape`: scalar/least equations, `MemoTransportLaws`, `MemoSelectedReports`, guards, `StoredTypeLeaf 0 2/1 2/3 1 base`, `CarrierShapeCases`, typing, `GroundNotLambda` | needs the three `StoredTypeLeaf` facts and `NoGroundLambdaLeaf` for `coherentBase former base₀`; they should follow from the `former` ones through `exact_OpenCoherentBase` (`.mp … .1`), not yet written; plus typing (C, A) |
| `pushBound` | `exact_ValidatedPushBound` + `exact_AdmittedPushBoundTransfer` | **no**: stated for `base = finiteResultBase s (variableFrontWindow Tg (boundFrontWindow Tg inner))` and needs `Preserves E boundObserver`, checked only for `X = boundEdgeFront _` (C, B) |
| `boundStep`, `lambdaStep` | `exact_BoundStepOnHeadWindow`, `exact_LambdaStepOnHeadWindow` | generic in `base`/leaves given `StoredTypeLeaf 3 1 base`, but take the literal raw equation (A) |
| `targetTyped` | `exact_SearchedBetaTyped A L₀ C s U c typing joined` | yes once typing/joined hold |
| `targetOutcome`, `outcomeTarget` | `exact_SearchedBetaOutcomeOnLiteralWindow`, `exact_SearchedOutcomeTargetOnLiteralWindow` | generic in `base`, `U`, leaves; literal raw equation (A) |
| prerequisite `JoinedAt` | `exact_OpenJoinedForwardRule`, `exact_OpenJoinedMemoInversion`, `exact_OpenJoinedBetaOutcome`, `exact_LiteralNeutralFromApplications`, `exact_OpenEnrichedApplicationClosure` (legacy) | generic in `X base T V baseM cv tv leaf other`; literal raw `selectedJoinedRaw` (A) |
| prerequisite `CarrierTypingCases` | from joined facts + K1 `exact_FreshCarrierOnFiniteFrontWindow` + K2 `exact_SeedLeastOnJoinedWindow` | K2 generic; **K1 no**: stated for `base = finiteResultBase s (variableFrontWindow Tg base₀)` (C) |
| prerequisites `GeneralSeedLeast`, `GroundNotLambda`, `CarrierShapeCases` | generic in `base`, `V` given `NoGroundLambdaLeaf base`, `HeaderedSyntaxLeaf V` | yes (`HeaderedSyntaxLeaf` for `zeroShiftSyntax` by `exact_OpenShapeFrontSyntax`) |

## 2. The three obstacles

**A. Raw-shaped suppliers versus the constructor guards.** G's checked root consumers assume
`A.raw = statRaw cv tv (compiledStat …) (fourHeadRaw … oldRaw)` (wrappers of the form
`branch (scopedLabelTest cv tv) raw (conjunction raw gate)`), and assume `JoinedAt`, `CarrierTypingCases`,
`CarrierDownward` on that same `A`. Every supplier of those premises, and of `boundStep`, `lambdaStep`,
`targetOutcome`, `outcomeTarget`, `variableTarget`, is stated on the source body built from the literal raw
`guardedRaw (strictDualRaw C s leaf other base base Tg Va Tg)`. A derivation in the source body of one raw
program is not a derivation in the source body of another (the positive operator contains the path
program), so nothing transfers by rewriting. On the final tuple these have to be re-derived from an
`ext` contract (erase always; introduction at non-constructor roots), by re-running the legacy proofs on
the new body: `NumberedWindowInternalLiteralJoinedForwardRuleProof` (163 lines, calls
`exact_OpenJoinedForwardFromRows`), `…JoinedMemoInversionProof` (146), `…JoinedBetaOutcomeProof` (200),
`…NeutralResidualProof` (88), `…EnrichedApplicationClosureProof` (164) and what they call, then
`…BoundStepProofV2`, `…LambdaStepProofV2`, the three searched-beta proofs and `…BetaTargetProgramFreshProofV1`.
Introduction of a raw step happens at application roots (forward rule, beta target), where the constructor
gates are vacuous; the B8 rows additionally create steps at arbitrary roots of the instance image, where the
gates are not vacuous (the constructor certificate of a body step must be re-established at the image).
Size not yet measured; no module of this kind exists. Recorded in `COMMON-TUPLE-INTERFACE.md` §4.A.

**B. Two exchange programs.** `Base = joinedBiAuxBase s X base Tg V tv baseM` determines `A.least`.
The recipe (`FINAL-WITNESS-RECIPE.md`, 10:48) takes `X = boundEdgeFront (lambdaExchangeFront X₁ Va)`;
`exact_OpenSelectedLambdaExchange` (`1795871142459675246-2629349`) and the bound-observer
preservation `exact_SelectedMemoPreservesBound` are for that form. The class-transport chain checked later
(`…StructuralStackExchangeConcreteAttachProofV1`, `…ConcreteClassTransportProofV1`, `…JoinedLeastProofV1`,
receipt `1795902270437276248-3464175`) is for `X = structuralExchangeProgram Pex` with no front. Neither
handoff notes the difference. One `X` must be chosen; then either the class transport is re-derived through
the two fronts, or bound-observer preservation and the lambda child exchange are re-derived for the
structural exchange. Layer 1 is stated for arbitrary `X` for this reason.

**C. Coherent base.** `base = coherentBase former base₀` (needed by the checked Fresh law and by the typed
matrix: the lexical report is available at every window address). K1
(`exact_FreshCarrierOnFiniteFrontWindow`, 563-line proof) and `exact_ValidatedPushBound` are stated for the
uncoherent `finiteResultBase s (variableFrontWindow …)` shape; the lambda child theorems
(`BoundLambdaReplay`, `FreeLambdaReplay`, `BoundLambdaChild…`, `OpenFormedLambdaWindow/Child`,
`TypedFormedLambdaChildExchange`) are for `lexicalResultBase`/`formedResultBase` without `coherentBase`.
Each needs a coherent-window version (introduce the lexical report next to the former one:
`exact_CoherentNonAuxWindowIntro`, `exact_CoherentWindowReplay`, `exact_CoherentWindowErasure` are checked).

## 3. The five rows

### 3.1 `variableTarget`

* Checked: `exact_SearchedVariableTargetFromRaw` (`…BetaTargetProgramFreshAssemblyProofV2`,
  `1795863646900354078-2493870`) — any installed `A`; hypotheses: raw equation
  `A.raw = guardedRaw (strictDualRaw C s (withBetaLeaf Va U leaves) other base base Tg Va Tg)`, least and scalar
  equations, `WindowEndpoints Q E`, `Preserves E L₀`, `MemoSelectedReports C s Base`, `OpenRankTypeGuards`,
  `ChildClosed W`, application-guard equation, `FreshRawInstance Q U`, `CarrierShapeCases A c Q`; conclusion is
  the field with `bt = searchedBeta A C s U`.
* Checked: `exact_SelectedLexicalMeasuredFresh` (`…LexicalMeasuredSelectionProofV1`,
  `1795898983790283818-3410551`): `FreshRawInstance (lexicalFreshWindow s F Decl DA R TV HV (namedMeasureBase
  (actualTermMeasure fallback))) (lexicalInstanceProgram F Decl TV HV)` with no replay/coverage/existence
  premise. By unfolding, these are the tuple's `Q` and `U`.
* Unproved: nothing specific to the row. It needs the tuple (layers 1–2) with the unwrapped raw; for the
  wrapped raw, obstacle A (one introduction site, at an application root, in
  `exact_TypedSingletonTargetAtApplication`).
* Handoff claim not confirmed: "variableTarget needs arbitrary earlier-child singleton preservation"
  (FINAL-WINDOW-INTEGRATION, SAME-A-BETA-INTEGRATION) — superseded by the measured Fresh receipt. The
  singleton *interchange* policy is not used by this row.

### 3.2 `instApplication`

* Checked open laws (all generic or keyed only to `joinedAuxiliaryWindow`/`joinedBiAuxBase`/`memoFilteredLeast`):
  environment split `exact_AdmittedInstanceCases` (`…3067126`); empty branch `exact_EmptyFrameApplication`
  (`…3067126`) — closes the `e = z` half; frame branch `exact_AdmittedMatrixApplicationImageCases`
  (`1795870534800797527-2611772`: two child matrix images and the destination parent least),
  `exact_FilteredAuxiliaryLeastCases`/`…Operands` (`1795872142800310886-2649224`), `exact_ImageAuxiliaryWindows`,
  `exact_JoinedWindowMinimum`, `exact_ImageApplicationCanonicalIntro` (`1795883565457087385-3085315`: both
  operand scalars and the application acceptance at the image parent), `exact_ScalarAtImageLeast`,
  `exact_AdmittedFrameInstanceIntro` (`1795871968462833747-2644555`), observation transport
  `exact_OpenObservationEdgeClosure`, `exact_PackedCommonLeastObservation`, `exact_FrameImageLeastTransfer`;
  class transport for one non-auxiliary structural exchange edge `exact_OpenActualJoinedStructuralNonAux{Attach,
  ClassTransport}` (`1795902270437276248-3464175`, for `X = structuralExchangeProgram Pex`); raw matrix images
  of an exchange pair `exact_OpenExchangeMatrixImages` (`1795897205176908550-3384976`); typed matrix
  `exact_OpenLexicalTypedMatrix`, `exact_SelectedTypedStackEntryImage`, `exact_TypedStackBoundPolicy`
  (`1795884412673602218-3107762`).
* Unproved links (frame branch), in dependency order:
  1. parsed inputs and address reports of `x`, `u`, `q`, `r` from the field's hypotheses
     (`…BetaTargetProgramApplicationBindingProofV1` has the operand reports; the report of `r` from the instance
     is not stated);
  2. window at the selected image parent and the destination type evidence
     (`ParentTypeEvidence`, context/type guards, type-code membership at `dst`): needs the typed matrix result
     turned into a coherent window report (`exact_CoherentWindowReplay`) at the frame's destination;
  3. **representative alignment** (the genuine law): if `fn` and `f'` have the same least at `(src, arrow)` then
     their matrix images have the same least at `(dst, arrow)` — needs (a) an image law for one memo edge
     `acceptEdge E src ty a b ⇒ image a = image b ∨ acceptEdge E dst ty (image a) (image b)` for arbitrary raw
     `a b` (checked only for one auxiliary step `exact_AuxiliaryImageEdgeStep` and, at raw level, for the
     structural exchange; the join of structural exchange image + typed images + attach is not written), then
     (b) `exact_OpenObservationEdgeClosure` + `exact_PackedCommonLeastObservation`;
  4. the free/bottom disjunctions of `exact_AdmittedFrameInstanceIntro` for `x`, `u`.
* Depends on: tuple layers 1–2, obstacle B (which `X` the memo edge is), obstacle C (coherent window intro at
  images). Does not read the raw program except through `carrierOn`/typing premises.

### 3.3 `instLambda`

* Checked: `exact_AdmittedBinderDiagonal` (`1795880624201339288-3001389`; keyed to `zeroShiftSyntax`,
  `H = shiftHitLiterals Va (matrixShiftHit Va)`, `U = matrixBetaAt Va H₀`, `admittedStack`-instance: gives the
  child image, the parent least for the lambda image and `U(arg, child) = pushedImage`),
  `exact_InstalledBinderFusion`, `exact_SelectedBoundFusion`, `exact_OpenMatrixFusion` (same receipt),
  `exact_CheckedFramePush/Nil/Pop`, `exact_AdmittedPushBoundTransfer` (`1795872020761912694-2645847`), lambda
  formation/children for the uncoherent formed base, `exact_OpenSelectedLambdaExchange`.
* Unproved links: empty-environment case (no binder lemma at `e = z`); lambda inversion of `q` to a raw
  `lambdaTerm binder body` with the body's depth; typing/carrier/non-neutrality of the lambda image `r`
  (no theorem types a lambda image; needs typed matrix + coherent lambda formation); **beta-result class
  transport**: the `AlignedBetaRow` runs `U` on class representatives chosen by `childGuardedLeast L₀`, the
  diagonal on the frame's own child and argument — their results must have the same least (same law as 3.2
  link 3, for `U` instead of the frame matrix; nothing on disk relates `matrixBetaAt` to `acceptEdge`);
  child window at the coherent `Q` (obstacle C); `pushed`/`instantiated` assembly for the pushed frame.
* Depends on: everything `instApplication` depends on, plus the lambda exchange (obstacle B) and coherent
  lambda child (C).

### 3.4 `variableInstanceStep`, `instanceStep`

* Checked: inversion of a searched target `exact_SearchedBetaPhysical`; `exact_SearchedBetaOutcomeOnLiteralWindow`
  (aligned row); `exact_HeadLambdaBodyStep` (`…BetaInstanceTransportProofV1`, `1795856354051641006-2393963`:
  a non-neutral step `x → y` is a body step of least lambda representatives; keyed to the literal raw);
  last links `exact_InstanceImageRawEdge`, `exact_InstanceImageEquality` (`1795866321683572824-79`, any `A`);
  special replays `exact_RetainedBodyInstanceStep`, `exact_SelectedFreeBottomPositive`,
  `exact_AtomicBetaRootCollapse`; matrix algebra `exact_MatrixInterchange` (for a supplied bound policy),
  singleton interchange non-hit regions, inner hit, outer hit, index support, shift/singleton naturality
  (`…3474703`, `…3446747`, `…3477392`), `exact_ScratchMappedPermutation`, `exact_RawMatrixBagTransport`.
* Unproved: (1) alignment of the row's class representatives with the step's least representatives;
  (2) acceptance of `y u` (resp. `x u`) at the same `u` and, for non-free `u`, a typed instance with a window;
  (3) **the replay**: a raw body step `a → b` with `U(arg,a) = left`, `U(arg,b) = right` gives a raw step
  `left → right` (or `left = right`) — proved only when `U` fixes both bodies, for the literal free→bottom
  step and for atoms; the general case is a case analysis over every raw rule (beta inside the body needs the
  singleton interchange; constructor rules need their certificates transported, cf. obstacle A);
  (4) the full singleton interchange bound policy: **no frozen statement exists**; the nearest are the premise
  `interchangeBound F G J L …` of `MatrixInterchange` and its two filled instances
  `OpenLexicalShiftSingletonBound`, `OpenMatrixShiftGapCompositionBound`. No module imports the inner-hit,
  outer-hit, non-hit or index-support results yet.
* These two rows are the farthest; they depend on the whole of 3.2/3.3's class transport and on obstacle A in
  its strong form.

## 4. Dependency order

    layer 0 (done) → layer 1 → { coherent StoredType/NoGround, coherent K1 } → layer 2 with ext = id
        → variableTarget (ext = id)
        → choice of X (B) → edge image law → instApplication → instLambda (also coherent pushBound, lambda child)
        → singleton interchange policy → raw replay → variableInstanceStep, instanceStep
    obstacle A (ext contract + re-derived raw-shaped rules) → the same rows on the final raw program

## 5. Handoff claims that could not be confirmed, or are superseded

* "variableTarget … singleton interchange policy is the last unpaid assembly" (round brief, from
  HANDOFF "Latest steering"): the interchange belongs to the step rows; see 3.1.
* FINAL-WITNESS-RECIPE step 2 "`X` … still being checked by separate column and open dispatch gates" and
  sol_classes_v2 "ConcreteClassTransport … installing it on the final shared A/P/Q remains parent work":
  both true, but they describe different `X` (obstacle B).
* FINAL-WINDOW-INTEGRATION "ContextReinstallationProofV2 … reconstructs the tuple": confirmed
  (`1795868764457698212-2573725`); it keeps the scalar, so the scalar had to be rebuilt as well — done in layer 0.
* `…RawDepthChildLambdaLexicalFrontSelection/OpenRows V1–V2` (a later window-level selection than the one
  accepted): no receipt for any of the six modules; drafts.
* "Choose the original head syntax program HV with HeadSyntaxFit HV": no such program is constructed on disk.

## 6. Coordination

`COMMON-TUPLE-INTERFACE.md` (this directory) holds the tuple's expressions, the `ext` contract asked of G and
the open points. G's `STATE.md` asks for `A.raw = statRaw … (fourHeadRaw … oldRaw)`, `admittedStack`, the
`Qc` equations and `JoinedAt`/`CarrierTypingCases`/`CarrierDownward`/`CarrierShapeCases` on the tuple; the
first three are compatible with layer 0 and the interface, the last group is obstacle A.

## 7. Lane results

| Gate | Receipt | Modules | Result |
|---|---|---|---|
| 1 | — | `…CommonTupleInstall{Targets,Proof}V1` | refused before compile (import path of a legacy module that exists only as a `NativeModule` twin) |
| 2 | `1795904886029527881-3497075` | `…CommonTupleInstallTargetsV1`, `…CommonTupleInstallProofV1` | pass; `exact_TypedContextPacket`, `exact_TypedContextInstallation`; standard three axioms |
