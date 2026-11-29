# Fable D — "visible programs" lane — ledger (append-only)

Round: local Fable-trio continuation, 27 November 2026. Rules: `../BRIEF.md` (with its 23:50 addendum:
compiler = `bash verification/remote-thinkpad/tp.sh gate MODULE…` from ROOT). Times are local (UTC−6).

- 23:46 Session start. Read in full: `../BRIEF.md`, `../fableB3/TYPED-COMPUTABILITY-MAP.md`,
  `../fableB2/LEDGER.md` (last two sections), `../fableB2/K1-OBLIGATIONS-NOTE.md`,
  `../root/K1-VARIABLE-NODE-FINDING.md`, the front-test templates
  (`…VariableFrontSyntax{Targets,NumericProof,OpenProof}V2`, `…VariableFrontWindow…V2`), `…FrontPacketV2`,
  `…FrontRowsTargetsV2/ProofV2`, `…TypedRowsTargetsV2`, `…GeneralSeedLeastProofV2`.
  `../fableC/` does not exist yet (no `REMAINING-PREMISES.md` to follow).
- 23:46 Findings from reading (not compiled):
  1. The D1 shape front for the syntax leaf **already exists in the legacy tree**:
     `NumberedWindowInternalCoverSelectedValidityTargets.selectedValidity V := conjunction V (headerAny layout)`
     with `layout = [(0,2),(1,2),(2,2),(3,1),(4,2),(5,5),(6,4)]`, calibration
     `ExactCoverSelectedValidityCalibration` and open law `ExactOpenCoverSelectedValidityHeaders`.
  2. A visible lambda front for the window leaf also exists:
     `NumberedWindowInternalCoverLambdaLexicalWindowTargets.lambdaLexicalBase s B T`
     (`branch (onRaw (header 2 2)) B (lambdaPositive s B T)`), calibration `ExactCoverLambdaLexicalBase`,
     and the whole decorated stack `precedingBase s (lambdaLexicalBase s seed T)` is calibrated by
     `NumberedWindowInternalLiteralJoinedLambdaBaseFitProof.exact_JoinedLambdaDecoratedBaseFit`.
  3. `…FrontPacketV2.exact_FrontLambdaJoinedMemoPacketAt` chooses `base₀`, `V₀`, `baseM₀` inside its proof
     (existential), so a re-selection at more fronts needs a regenerated packet; K1
     (`FreshCarrierOnFrontWindow`) is stated for arbitrary `base₀ V₀ baseM₀` under the variable fronts, so
     new fronts placed *inside* the variable fronts re-close K1 by instantiation.
- 23:46 Lane helper `ns.sh` (prints the file declaring a namespace; read-only).
- 00:55 (28 Nov) Step 1, `GroundNotLambda`. Decision: a front test on the window leaf that reads the head
  cell only (`lambdaClipWindow`), not the observed lambda callback; reasons in
  `GROUND-NOT-LAMBDA-SOURCE-MAP.md` (the failed neutral test gives the tag, not the arity).
  Targets frozen (definitions only), all under `LogicLineages/NativeModule/PersistentMarking/`:
  `Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2.lean` sha256
  `f560429acc9dc36b16feb50728875fc992fd03b843ab15620f8321cf48d9cc98` (`lambdaClipWindow`,
  `LambdaClipWindowCalibrated`, `NoGroundLambdaLeaf`, `OpenLambdaClipWindow`,
  `VariableFrontKeepsNoGroundLambda`);
  `Paper16AccessibilityMilestoneGroundNotLambdaTargetsV2.lean` sha256
  `20cd881010afad42c55c167f80530276078b0cf5449ff582327a6bfc49fe79c6` (`GroundNotLambdaOnJoinedWindow`).
  Hashes are binding from the first compile. Written, not gated: suppliers
  `…VisibleFrontSupportV2`, `…CarrierWindowSupportV2`; proofs `…LambdaClipWindowNumericProofV2`,
  `…LambdaClipWindowOpenProofV2`, `…GroundNotLambdaProofV2`. Gate 1 launched on the seven modules
  (log `gate-1-ground-not-lambda.log`).
- 01:05 **GATE 1 PASS**, receipt `1795845755678476995-2269894` (3,967 rows, every row rc 0; first attempt;
  compiled on the ThinkPad; log `gate-1-ground-not-lambda.log`; no `sorryAx`). Modules
  (`…Paper16AccessibilityMilestone…`): `VisibleFrontSupportV2` (`nonzeroBranchElim`, `tagAccept`,
  `tagReject`, `headerReject`), `LambdaClipWindowTargetsV2` (`f560429a…`, **frozen from here**),
  `LambdaClipWindowNumericProofV2` (**`exact_LambdaClipWindowCalibrated`**),
  `LambdaClipWindowOpenProofV2` (**`exact_OpenLambdaClipWindow`**,
  **`exact_VariableFrontKeepsNoGroundLambda`**), `CarrierWindowSupportV2` (`inputsTransport`,
  `carrierWindowCases`, `joinedWindowHalves`, `baseValueAtNonAuxWindow`, `lambdaHeaderOfNotNeutral`),
  `GroundNotLambdaTargetsV2` (`20cd8810…`, **frozen from here**), `GroundNotLambdaProofV2`
  (**`exact_GroundNotLambdaOnJoinedWindow : GroundNotLambdaOnJoinedWindow`**). Axioms everywhere
  `propext`, `Classical.choice`, `Quot.sound`. One linter warning (an unused `change` in the private
  numeric lemma `headOfZero`), left as is. Evidence `GROUND-NOT-LAMBDA-EVIDENCE.json` (source hashes on
  disk equal the receipt's). Peak RSS of the three largest rows about 1.32 GiB against the 1.5 GiB cap:
  import footprint of the row proofs is near the limit — keep further imports private and few.
  Status of the row: a theorem for every installed window with the exported scalar equation whose strict
  window leaf has `NoGroundLambdaLeaf`; the reference window still has to be re-selected at the clipped
  leaf (planned together with the D1 front, one re-selection).
- 01:25 Session interrupted (account limit) and released by root. State at the interruption, recorded
  now: gate 1 as above (nothing else gated). On disk, **UNGATED, never compiled**:
  `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneCarrierShapeTargetsV2.lean`
  (D1 targets: `HeaderedSyntaxLeaf`, `shapeFrontSyntax`, `ShapeFrontSyntaxCalibrated`,
  `OpenShapeFrontSyntax`, `UnitAuxSyntaxHeaders`, `CarrierShapeCases`,
  `CarrierShapeCasesOnJoinedWindow`), sha256 at this entry
  `80da5ecc8c4938ebdfdc4f8f86c264f5ca61fdcb489ee18b5a5413a58d14c808`. Not binding: no proof module
  exists yet, and root's order (same message) is to state D1/D2/N4 so that they are, or directly give,
  fields of Fable C's `SubstitutionRows`; the file may therefore still change before its first compile
  (if it does, the superseded text goes to `../drafts/fableD/`).
  Reading that fixed D1's design (not compiled): the syntax-leaf dispatch front already exists
  (`selectedValidity`, with `exact_CoverSelectedValidityCalibration`,
  `exact_OpenCoverSelectedValidityHeaders`, `exact_OpenCoverHeaderFields`); the memo eliminations
  needed to reach the leaf from a carrier exist (`exact_OpenCoveredMemoObservations`,
  `exact_OpenCoverSharedMemoRowCases`, `exact_OpenCoverSelectedMemoZero`).
- 01:10 (clock corrected: the two entries above stamped 01:05/01:25 were written at about 00:10 and
  00:52 local; `date` at this entry: 01:10) D1. Read `../fableC/REMAINING-PREMISES.md` and
  `SubstitutionRows`: D1 is the case analysis under field 4 `shape`, which additionally needs
  `storedTypeFits` (tags 0, 3), D2/D3 (tag 6) and the `depth` program — table in
  `CARRIER-SHAPE-SOURCE-MAP.md`. The D1 targets file is kept unchanged (sha256 `80da5ecc…14c808`).
  Proof modules written, not gated: `…CarrierShapeLeafProofV2` (`exact_ShapeFrontSyntaxCalibrated`,
  `exact_OpenShapeFrontSyntax`, `exact_UnitAuxSyntaxHeaders`; suppliers `headersIntro`, `headersCases`,
  `headerRejectOfNot`, `auxSyntaxNonAuxLeaf`), `…CarrierShapeProofV2`
  (`exact_CarrierShapeCasesOnJoinedWindow`). Gate 2 launched on the three (log `gate-2-carrier-shape.log`).
- 00:55 (`date`; the stamps "00:55 (28 Nov)", "01:05", "01:25", "01:10" above were estimates and are
  wrong by up to an hour — the order of entries is right; from here every stamp is `date` output)
  **GATE 2 PASS**, receipt `1795848896953673916-2299684` (3,972 rows, every row rc 0; first attempt;
  ThinkPad; log `gate-2-carrier-shape.log`; no `sorryAx`): `…CarrierShapeTargetsV2`
  (`80da5ecc…14c808`, **frozen from here**), `…CarrierShapeLeafProofV2`
  (**`exact_ShapeFrontSyntaxCalibrated`**, **`exact_OpenShapeFrontSyntax`**,
  **`exact_UnitAuxSyntaxHeaders`**; `headersIntro`, `headersCases`, `auxSyntaxNonAuxLeaf`),
  `…CarrierShapeProofV2` (**`exact_CarrierShapeCasesOnJoinedWindow : CarrierShapeCasesOnJoinedWindow`**
  — D1). Axioms `propext`, `Classical.choice`, `Quot.sound` (`headersIntro`/`headersCases`: `propext`,
  `Quot.sound`). Five legacy modules compiled cold in this gate and passed unchanged:
  `NumberedWindowInternalCoverSelectedValidity{Numeric,Open}Proof`, `…CoverSelectedMemoZeroProof`,
  `…CoverHeaderFields{Selectors,Open}Proof`. Evidence `CARRIER-SHAPE-EVIDENCE.json`. Peak RSS 1.32 GiB.
  Next: the single re-selection (clipped window leaf + shape front), by script from Fable B2's chain.
- 00:59 Re-selection. Generator `regen_shape.py` written and run once (it refuses to overwrite).
  Sources (untouched) and their sha256: `…FrontPacketV2` `d216dcf3ef7f584f16a0673f0900a0549b118bcd91679168f126881ba1d18b6e`,
  `…FrontRulesV2` `a6ab141c9a4059b3e4a3ed128af5aa5ca006a7f07acf68d4b66b0de75fdb6be1`,
  `…FrontWindowTargetsV2` `d44be49d3cee962e4d188e425598838194307d98a7b0448ad1dd17032c990920`,
  `…FrontWindowProofV2` `b914f1d6605f541ff7f4ca769a72fbabc165cf4d64f2e9ca497d500ec57bfff5`,
  `…FrontSubstitutionTargetsV2` (Fable C) `0be86f9467dfcb27e3cdb28fa8aa85cda4beb1f6afb5a776505e958d81663ca7`;
  coordinator's `NumberedWindowInternalLiteralLambdaJoinedMemoPacketProof` at this time
  `4d9bbc3f0218b1fce0edb50744b6afc460907244e623fa00efd4649b6445d897`.
  Targets frozen (generated statements; hashes binding from first compile):
  `…ShapeWindowTargetsV2` `94270d73eac46642eb49f3a7828de46171085ef8862490639b2d9a142b4bed04`,
  `…ShapeTypingTargetsV2` `6be062a52432f5f9d5df7af9ffd25437de0b871739298dfadc944ffac75394d1`,
  `…ShapeRowsTargetsV2` `e8f9bee2148ec2a488a9775dbb2aabc4676e4404e44a27d17ef5c7da0c24efc9`.
  Written, not gated: `…ShapePacketV2`, `…ShapeRulesV2`, `…ShapeWindowProofV2` (generated),
  `…ShapeTypingProofV2`, `…ShapeRowsProofV2` (hand-written). Source map `SHAPE-WINDOW-SOURCE-MAP.md`.
  Gate 3 launched on the eight modules (log `gate-3-shape-window.log`).
- 01:00 **GATE 3 PASS**, receipt `1795849187679720321-2302992` (every row rc 0; first attempt; ThinkPad;
  log `gate-3-shape-window.log`; no `sorryAx`). Modules (`…Paper16AccessibilityMilestone…`):
  `ShapePacketV2` (`exact_ShapeLambdaJoinedMemoPacketAt`), `ShapeRulesV2`
  (`exact_ShapeLambdaJoinedRulesAt`), `ShapeWindowTargetsV2` (`94270d73…`, **frozen from here**),
  `ShapeWindowProofV2` (`exact_ShapeLambdaWindow`, `exact_ShapeLiteralWindowWithSeedLeast`),
  `ShapeTypingTargetsV2` (`6be062a5…`, **frozen from here**), `ShapeTypingProofV2`
  (`exact_ShapeLiteralWindowTyping`: K1, K2, `CarrierTypingCases`, `TypedCarrierComputability → AllTerms`
  re-closed), `ShapeRowsTargetsV2` (`e8f9bee2…`, **frozen from here**), `ShapeRowsProofV2`:
  **`exact_ShapeLiteralWindowRows : ShapeLiteralWindowRows`** — one window per closed `K`, at the clipped
  window leaf and the shape-front syntax leaf, exporting everything `exact_FrontLiteralWindowRows` and
  Fable C's `exact_FrontLiteralWindowSubstitution` export (including
  `∀ P, SubstitutionRows A L₀ U c P → AllTerms A c`), the leaf laws `HeaderedSyntaxLeaf V` and
  `NoGroundLambdaLeaf base`, and for every `c`: **`GroundNotLambda A c`** (theorem),
  **`CarrierShapeCases A c Q`** (D1, theorem), and
  `NeutralReducts A c → LambdaReducts A L₀ U c → LambdaInstances A L₀ U c → AllTerms A c`.
  Axioms `propext`, `Classical.choice`, `Quot.sound`. Evidence `SHAPE-WINDOW-EVIDENCE.json`.
  On this window `lem:arithmetic-accessibility` rests on three rows (was four), or on
  `SubstitutionRows`. Register unchanged.
- 01:01 N4, first half. Targets frozen (definitions only; the docstring is the source map):
  `…BoundNeutralTargetsV2`, sha256 `473bc8ddb814b6d362efa5b3d11818b2a53902ea13dbe0b52781b9db58d0849a`
  (`boundSource = atomSource 1 2`, `BoundNeutral` = field 12 `boundNeutral` of `SubstitutionRows` for
  any `P` with `P.bound = boundSource`). Proof written: `…BoundNeutralProofV2`. Gate 4 launched
  (log `gate-4-bound-neutral.log`).
- 01:02 **GATE 4 PASS**, receipt `1795849333874764155-2304989` (every row rc 0; first attempt; ThinkPad;
  log `gate-4-bound-neutral.log`; no `sorryAx`): `…BoundNeutralTargetsV2` (`473bc8dd…`, **frozen from
  here**), `…BoundNeutralProofV2`: **`exact_BoundNeutral : BoundNeutral`** (axioms `propext`,
  `Classical.choice`, `Quot.sound`). Evidence `BOUND-NEUTRAL-EVIDENCE.json`.
- 01:04 `EXPLICIT-RULES-SCOPE.md` written (reading, nothing compiled): functions realized by
  `leaves 0…5,7` (`LeafFit` against `NumberedWindowRootDispatchAlgorithm.parts`), `other`
  (`ActualFallback`), `seed`/`H` (`DepthInstanceFit`, `ShiftHitFit`); no explicit program found for
  any of them (existence from `Primrec` only), but three visible fronts not listed in B3's map:
  `leafAtAuxiliary` (rules 0–5 reject on tag-6 sources), `singletonAtoms`/`singletonBound`/
  `singletonLambda` (instance program visible on atoms, bound and lambda rows; `seed` reached on tags
  4, 5, 6), `shiftHitLiterals` (`H` reached on tags 2, 4, 5, 6). Templates for one-tag replacement:
  `withBetaLeaf` + `exact_LiteralBetaLeafFit`. Recommended proof of concept: the lower rule (tag 1).
  **No rule program was implemented.**
- 01:05 Positive lambda shape. Targets frozen (definitions only; the docstring is the source map):
  `…LambdaShapeTargetsV2`, sha256 `e930639c47f9492917f03343c624288d931df47a17e2d79e7c8969488b767002`
  (`NonNeutralLambdaShape`, `NonNeutralLambdaShapeFromCases`: a carrier failing the neutral test is
  literally `(2; dom, body)`, from `CarrierShapeCases` alone). Proof written: `…LambdaShapeProofV2`.
  Gate 5 launched (log `gate-5-lambda-shape.log`).
- 01:05 **GATE 5 PASS**, receipt `1795849513077302347-2307124` (every row rc 0; first attempt; ThinkPad;
  log `gate-5-lambda-shape.log`; no `sorryAx`): `…LambdaShapeTargetsV2` (**frozen from here**, hash in
  the entry above), `…LambdaShapeProofV2`: **`exact_NonNeutralLambdaShapeFromCases :
  NonNeutralLambdaShapeFromCases`** (axioms `propext`, `Classical.choice`, `Quot.sound`). Evidence
  `LAMBDA-SHAPE-EVIDENCE.json`.

## State and next (end of this session, 01:05 on 28 November)

Five gates, all first-attempt passes, all on the ThinkPad; standard axioms only; no `sorryAx`; no failed
gate; nothing moved to `drafts/`; no existing `.lean` file edited; no Git, no ssh by this lane.

| Gate | Receipt | Theorems (modules `…Paper16AccessibilityMilestone…`) |
| --- | --- | --- |
| 1 | `1795845755678476995-2269894` | `exact_LambdaClipWindowCalibrated` (`LambdaClipWindowNumericProofV2`); `exact_OpenLambdaClipWindow`, `exact_VariableFrontKeepsNoGroundLambda` (`LambdaClipWindowOpenProofV2`); `exact_GroundNotLambdaOnJoinedWindow` (`GroundNotLambdaProofV2`); suppliers in `VisibleFrontSupportV2`, `CarrierWindowSupportV2` |
| 2 | `1795848896953673916-2299684` | `exact_ShapeFrontSyntaxCalibrated`, `exact_OpenShapeFrontSyntax`, `exact_UnitAuxSyntaxHeaders` (`CarrierShapeLeafProofV2`); `exact_CarrierShapeCasesOnJoinedWindow` — D1 (`CarrierShapeProofV2`) |
| 3 | `1795849187679720321-2302992` | `exact_ShapeLambdaJoinedMemoPacketAt`, `exact_ShapeLambdaJoinedRulesAt`, `exact_ShapeLambdaWindow`, `exact_ShapeLiteralWindowWithSeedLeast`, `exact_ShapeLiteralWindowTyping`, **`exact_ShapeLiteralWindowRows`** (`ShapeRowsProofV2`) — the new reference window |
| 4 | `1795849333874764155-2304989` | `exact_BoundNeutral` (`BoundNeutralProofV2`) — field `boundNeutral` at `boundSource = atomSource 1 2` |
| 5 | `1795849513077302347-2307124` | `exact_NonNeutralLambdaShapeFromCases` (`LambdaShapeProofV2`) |

Frozen Targets modules of this lane: `LambdaClipWindowTargetsV2`, `GroundNotLambdaTargetsV2`,
`CarrierShapeTargetsV2`, `ShapeWindowTargetsV2`, `ShapeTypingTargetsV2`, `ShapeRowsTargetsV2`,
`BoundNeutralTargetsV2`, `LambdaShapeTargetsV2` (hashes in the entries above and in the evidence files).
No ungated draft.

**What this establishes.** `exact_ShapeLiteralWindowRows`: for every closed source universe one
installed window, built by the packet construction at the window leaf
`variableFrontWindow Tg (lambdaClipWindow base₀)` and the syntax leaf
`variableFrontSyntax tv (selectedValidity V₀)`, on which everything `exact_FrontLiteralWindowRows` and
Fable C's `exact_FrontLiteralWindowSubstitution` export holds again (K1, K2, `CarrierTypingCases`,
`GeneralSeedLeast`, four rows ⟹ `AllTerms`, `∀ P, SubstitutionRows A L₀ U c P → AllTerms A c`), and on
which `GroundNotLambda A c` and D1 `CarrierShapeCases A c Q` are theorems, so that
`NeutralReducts → LambdaReducts → LambdaInstances → AllTerms` (three rows). It supersedes the windows of
`exact_FrontLiteralWindowRows` / `exact_FrontLiteralWindowSubstitution` as the reference window; it is a
new existential selection. The comparison register is unchanged (161/6):
`lem:arithmetic-accessibility` is not proved.

**Not done, with the exact reason.**

1. **D2 (child addresses).** Not started. Tag 6 at the syntax level exists
   (`NumberedWindowInternalLiteralNormalizedAuxSyntaxPartsProof.exact_OpenUnitAuxSyntaxParts`); the child
   *windows* need the converse of `exact_OpenJoinedAuxiliaryParent`, i.e. the positive branch of
   `strictAuxUpdate` at an auxiliary row (`strictAuxPositive G`: visible code, unwritten elimination) and
   the same for `coveredUpdate`; lambda and head rows need the window leaf visible at tags 2, 4, 5 with
   the full header: the legacy decorated leaf `precedingBase s (lambdaLexicalBase s seed T)`
   (calibrated by `exact_JoinedLambdaDecoratedBaseFit`, open law
   `exact_OpenCoverLambdaLexicalWindow`) placed under `lambdaClipWindow` — one more run of
   `regen_shape.py`-style generation, with a pass-through law for each front. Missing statement, lambda
   case: on the reference window, from `windowAt Q ctx ty (2; dom, body)`: `∃ cod, ty = rawCons dom cod ∧
   windowAt Q (rawCons dom ctx) cod body` (the coordinator's `exact_OpenJoinedLambdaNonRecursiveDescent`
   gives it for children with both selectors zero; auxiliary and nested-lambda children are open there).
2. **`shape` (field 4 of `SubstitutionRows`)** is not a theorem: beyond D1 it needs `storedTypeFits` at
   tags 0, 1, 3 (window leaf visible at those tags; tag 0 is, by the variable front — composition
   unwritten), D2/D3 for tag 6, and the `depth` program. Table in `CARRIER-SHAPE-SOURCE-MAP.md`.
3. **N4 `boundStep` (field 13)** and **B6**: need a new front in the *raw* slot; four missing statements
   listed in `EXPLICIT-RULES-SCOPE.md` §4 (numeric tag-1 analogue of `ExactConcreteAtomicRawStep`;
   wrapper calibration; open laws; reinstall of the raw slot, which is not a text substitution because
   `guardedRaw` is opened by name in the joined-rules proofs).
4. **Explicit rule programs (H1, B8).** Scope written (`EXPLICIT-RULES-SCOPE.md`); **no rule program
   implemented**, including the recommended proof of concept (lower, tag 1).

**Next, in order:** (i) N4 raw front + lambda-source front on `leaves` in one raw-slot re-selection
(§4, §5 of the scope note); (ii) D2 for auxiliary rows (visible code) and the decorated window leaf for
tags 2–5; (iii) the lower rule as the first explicit rule; (iv) `storedTypeFits` at tag 0 on the
reference window (`freeSource` branch of `shape`).

**Dependencies not of this lane.** The closure of gate 3 contains Fable B2's chain, Fable B3's and Fable
C's proof modules (`TypedRowsProofV2`, `GeneralSeedLeastProofV2`, `SubstitutionInductionProofV2`) and
the coordinator's packet proof (sha256 recorded above). If any of them changes, rerun
`regen_shape.py` into fresh names and re-gate.
