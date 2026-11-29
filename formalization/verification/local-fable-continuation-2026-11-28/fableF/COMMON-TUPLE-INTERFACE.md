# Common final tuple — interface between lanes F and G

Maintained by Fable F. Version 2, 28 November 2026 (after gate 6 of lane F; v1 was after gate 2). G: put requests in
`../fableG/TUPLE-REQUESTS.md`; I read it and the G ledger before each change here and answer in §6.
Module prefix `…` = `LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestone`.

## 1. What is fixed and checked now (layers 0, 1, 2a)

Use the **V2** modules (V1 of layers 0 and 2a stay checked; V2 differs only by fixing the probes first).

**Layer 0** — `…CommonTupleInstallProofV2.exact_TypedContextInstallation` (receipt `1795905914289270715-3511993`,
target `…CommonTupleInstallTargetsV2`, sha256 `e426d09ef2ce1f506c63f3da445233fd3d0984da491bcb9ca4ff57eec6606e59`):
for closed `K` there are `tv` (`ActualTypeGuard tv`) and `oldLeaf` (original `LeafFit` of `leafAtAuxiliary oldLeaf`)
such that for every `W L : Program 3` with `ActualPackedWindow (fixed S K) W`, `ActualLeastCalibration (fixed S K) L`
there is `placed : Inputs` with `placed.applicationGuard = applicationGuard i L`, and then **for every**
`raw : Program 5` with `ActualRawCalibration S.entries (fixed S K) raw` there is
`A : InstalledWindow S K (sourceWindow K)` with

    A.probes       = placed                   -- chosen before raw: `chosenH placed (sourceWindow K)` may occur in raw
    A.typeGuard    = tv
    A.contextGuard = typedContextGuard tv
    A.raw          = raw                      -- literally the supplied program, no extra wrapper
    A.least        = L
    A.scalar       = finiteScalar (addressScalar (typedContextGuard tv) tv W L) (finiteCodes (sourceWindow K))   -- = i
    A.application  = applicationCore L
    A.probes.applicationGuard = applicationGuard A.scalar A.least

**Layer 1** — `…CommonTupleLexicalFitsProofV1.exact_LexicalFits` (receipt `1795905439945191644-3504621`): the
calibrations of the lexical `Q`, `L`, `Va`, `U`, of `coveredMemoWindow C s base Tg Va` and
`strictSealedWindow C s base Tg`, the raw-free memo laws and `FreshRawInstance Q U`, for arbitrary calibrated
`TV`, `HV`, measure fallback and exchange `X`.

**Layer 2a** — `…CommonTupleRawFreeProofV2.exact_RawFreeTuple` (receipt `1795905914289270715-3511993`, target
`…CommonTupleRawFreeTargetsV2`, sha256 `138821965d40ce46dedd5dbc306dbbe2ebb61d89cfd902be9e3e28c243ec0be1`): ONE
choice of `tv HV F Decl DA R fallback oldLeaf` for closed `K`; then for every `X` with `ActualTermExchange s X`,
on the expressions of §2: everything of layer 1, `HeaderedSyntaxLeaf V`, `NoGroundLambdaLeaf base`,
`StoredTypeLeaf 0 2 / 1 2 / 3 1 base`, a `placed` as in layer 0, and for every calibrated `raw` an installed `A`
with the eight equations above (at `W = Q`, `L = memoFilteredLeast C Base s`) and, for every `c`,
`CarrierShapeCases A c Q`, `GroundNotLambda A c`, `GeneralSeedLeast A c`, `FreshSeedLeast A c`.

Consequence for G: the scalar, the least and the probes do not read the raw program, so every constructor
program that reads `A.scalar`/`A.least`/`chosenH A.probes W` can be written with these expressions **before** the
raw program is fixed, and the raw program may then be any calibrated `Program 5` built from them. `Q.below` reads
`A.path`, which is defined from the final `A.raw`; it is chosen last and occurs in no installed program.

## 2. Program expressions of the tuple (those fixed so far)

`s = fixed S K`, `W = sourceWindow K`, `tv` as above, `cv = typedContextGuard tv`.

| name | expression | status |
|---|---|---|
| `HV` | a program with `HeadSyntaxFit HV` (`…StructuralStackAdmissionTargetsV3`) | from the legacy `NumberedWindowSyntaxProgramProof.headProgram`; chosen in layer 2a |
| `F Decl DA R` | from `…BetaInstanceTransportLexicalSeedSelectionProofV3.exact_SelectedLexicalIntrinsicSeed s tv HV` | checked `1795898983790283818-3410551` |
| `Ann` | `annType F Decl` | |
| `Pl` | `typedTermPrograms s F Decl DA R tv HV` | |
| `V₀` | `Pl.syntaxGuard = structuralSyntax Ann tv HV` | `ActualRawSyntax V₀` checked |
| `base₀` | `lexicalBase Pl = lexicalIntrinsicBase V₀ Ann (structuralAdmission s Ann tv HV) (selectedTermRequirements R Ann (annArgs F Decl) DA)` | `IntrinsicWindowCalibrated s base₀` checked |
| `T`, `Tg` | `finiteTypeProgram s tv`, `selectedBiAuxType s T tv` | fit checked (`exact_FiniteTypeProgramFit`) |
| `former` | `nullaryResultBase s base₀ Tg` (= `lexicalFormer s F Decl DA R tv HV`) | fits checked separately |
| `base` | `coherentBase former base₀` | `exact_CoherentBaseFit` checked |
| `V`, `Va` | `zeroShiftSyntax V₀ tv`, `unitAuxSyntax V tv` (= `lexicalInstanceSyntax F Decl tv HV`) | fits checked separately |
| `baseM` | `namedMeasureBase (actualTermMeasure fallback)`, `fallback` = the calibrated measure of `exact_SelectedFactoredCover` | fit checked (`exact_ConstructorMeasureColumns`) |
| `C` | `measuredStrictCover V tv baseM` | |
| `Q` (window, = slot guard) | `joinedAuxiliaryWindow s base Tg V tv baseM` (= `lexicalFreshWindow s F Decl DA R tv HV baseM`) | `ActualPackedWindow s Q` checked (layer 1) |
| `X` (exchange inside `Base`) | **NOT SETTLED** — see §4 | |
| `Base`, `E`, `L₀`, `L` | `joinedBiAuxBase s X base Tg V tv baseM`, `recursiveTypedMemo Base`, `packedLeastOn C E s`, `memoFilteredLeast C Base s` | |
| `i` (= `A.scalar`) | `finiteScalar (addressScalar cv tv Q L) (finiteCodes W)` | |
| `H₀ H₁ U` | `matrixShiftHit Va`, `shiftHitLiterals Va H₀`, `matrixBetaAt Va H₀` (= `lexicalInstanceProgram F Decl tv HV`) | `exact_InstalledMatrixFits`, `exact_MatrixShiftFits` checked |
| `slot` | `guardedChildLeast Q L` | |
| stack `P` | `admittedStack i cv L (stackMatrixFrameSeed H₁) constructorHead (constructorArgument i slot (K.map encodeTy))` | G's `exact_AdmittedConstructorOutput` is for arbitrary `H`, so it applies |
| `Qc` | `rank = headRank S K`, `base/extras = coordinateBag i slot (K.map encodeTy) false/true`, `label = constructorLabel`, `omega = ordinaryHeader`, `below = compareConstructors (dCore i A.path permutation) Qc₀ baseFuel extrasFuel` with `Qc₀` the same record with `below = constantZero 2` (shape of V10's `selectedOrderedConstructors`) | `baseFuel = statPairFuel C s K` (fixed by G's Stat consumer), `extrasFuel` free |
| `N`, `bt` | `headRankBound S K`, `searchedBeta A C s U` | |

## 3. The raw program: owned by G, with a contract F relies on

    leaf    = withBetaLeaf Va U (headFrontLeaf (front (leafAtAuxiliary oldLeaf)))
    rawOld  = guardedRaw (strictDualRaw C s leaf (lambdaFallback (headOther other₀)) base base Tg Va Tg)
    A.raw   = ext rawOld

* `front : (Nat → Program 3) → Nat → Program 3` with the fit-preservation hypothesis of
  `FiniteAddressedTargetsV2` (`LeafFit … leaves → LeafFit … (front leaves)`), `other₀ : Program 3`
  (G's `typedConstructorFrames Ann` — then `rawOld = typedStrictDualRaw C s leaf Ann base base Tg Va Tg`,
  calibration `exact_AdmittedStrictDualRawCalibration`), and `ext : Program 5 → Program 5` are **G's to fix**.
  F's rows are written for arbitrary `front`, `other₀`.
* What F needs from `ext` (please state these two as theorems about your composite wrapper, for arbitrary
  inner raw, in any body `B` and context `Γ`):
  1. **erase**: `programGraph (ext raw) (suc z) xs → programGraph raw (suc z) xs`;
  2. **non-constructor introduction**: `programGraph raw (suc z) ![ctx,ty,q,w,r]` and "the root cell of `q` is
     not one of the guarded constructor roots" (in the vocabulary your wrappers test: `rawRootAt` zero at the
     five guarded (tag, arity) pairs, or scope test zero) `→ programGraph (ext raw) (suc z) ![ctx,ty,q,w,r]`;
  3. calibration: `ActualRawCalibration … raw → ActualRawCalibration … (ext raw)` under your stated
     calibrations of `i`, `Q`, `L` (already checked for `guardedHeadRules`; needed for the composite).
  `…ConstructorRuleRowsContextTypedRawWrappedCasesProofV1` looks like 1 and 2 for `statRaw … (fourHeadRaw …)`;
  tell me the exact theorem names if so.

## 4. Open points (do not build on these yet)

* **A. Raw-shaped suppliers.** Every checked supplier of `JoinedAt`, `BoundStep`, `LambdaStep`,
  `targetOutcome`, `outcomeTarget` and of `variableTarget` takes the literal equation
  `A.raw = guardedRaw (strictDualRaw …)` (the legacy rules `exact_OpenJoinedForwardRule`,
  `exact_OpenJoinedMemoInversion`, `exact_OpenJoinedBetaOutcome` are stated on the source body built from that
  raw program). None is stated for `ext rawOld`, and a derivation in one source body is not a derivation in
  another. So on the final tuple these premises are **not yet available**; they have to be re-derived through
  the contract of §3. Until that exists, constructor rows should keep `JoinedAt A L₀ U c`,
  `CarrierTypingCases A c`, `CarrierDownward A c`, `CarrierShapeCases A c Q` as named premises on an arbitrary
  installed `A` with the equations of §1–§3 (as G's existing theorems do). `CarrierShapeCases`,
  `GeneralSeedLeast`, `GroundNotLambda` do not read the raw program and will be supplied on the tuple directly.
* **B. The exchange `X` inside `Base`.** The recipe of 10:48 uses
  `X = boundEdgeFront (lambdaExchangeFront X₁ Va)`; the class-transport suppliers checked later
  (`…StructuralStackExchangeConcreteClassTransportProofV1`, receipt `1795902270437276248-3464175`) are stated
  for `X = structuralExchangeProgram Pex` with no front. The pushed-bound supplier needs
  `Preserves (recursiveTypedMemo Base) boundObserver`, checked only for `boundEdgeFront _`. One `X` has to be
  chosen and the other side re-derived. This affects `A.least`, hence `slot`, `i` — as expressions they stay
  `memoFilteredLeast C Base s` etc.; only the `X` inside `Base` is undetermined. Keep `X` a variable.
* **C. `base`.** `pushBound` and the fresh-carrier row K1 of the 23-field selection are stated for
  `base = finiteResultBase s (variableFrontWindow Tg (boundFrontWindow Tg inner))`; the tuple's
  `base = coherentBase former base₀` has the extra outer `coherentBase`. Both rows need a coherent-window
  version (F).

## 5. What a constructor row may assume on the tuple ("✓" = checked on the tuple for arbitrary calibrated `X` and `raw`; "raw" = blocked by 4.A)

`Closed K` ✓ · the eight equations of §1 ✓ (layer 0/2a V2) · `P.head = constructorHead`,
`P.argument = constructorArgument A.scalar slot (K.map encodeTy)` ✓ (G: `exact_AdmittedStackEquations`) ·
`Qc` equations ✓ (G: `exact_SelectedConstructorsInstallation`) · `A.raw = ext rawOld` ✓ by choosing `raw := ext rawOld`
**once `ext rawOld` is calibrated** (see §6.3) · `CarrierShapeCases A c Q` ✓ · `GeneralSeedLeast A c` ✓ ·
`GroundNotLambda A c` ✓ · `FreshSeedLeast A c` ✓ · `MemoSelectedReports`, `WindowEndpoints`, `Preserves`, `CanReverse`,
`OpenRankTypeGuards` ✓ · `JoinedAt A L₀ U c` raw · `CarrierTypingCases A c` raw (and K1 at the coherent base, 4.C) ·
`CarrierDownward A c` raw (it is `exact_CarrierDownwardFromSeedLeast` from the joined rules + `GeneralSeedLeast`) ·
`BoundStep`, `LambdaStep` raw · `LambdaFact A L₀ U c` — needs F's three beta rows.

## 6. Answers to G's requests (`../fableG/TUPLE-REQUESTS.md` as of 16:43)

1. **Probes before raw** — done: layer 0 V2 and layer 2a V2 fix `placed` before `raw` and export `A.probes = placed`.
   So `H := chosenH placed (sourceWindow K)` and
   `raw := constructorExt S K C (typedContextGuard tv) tv i Q L H Qc₀ rawOld` is a definition, and the installed
   window has `A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar Q A.least (chosenH A.probes W) Qc₀ rawOld`
   after rewriting with the equations (= `fiveRootRaw A C Q Qc₀ rawOld` by your `exact_ExtIsFiveRootRaw`).
2. **`ConstructorInstallation`** (your item 1): compatible. `W₀ := Q`, `C := measuredStrictCover V tv baseM`,
   `baseFuel = statPairFuel C (fixed S K) K` accepted; `oldRaw := rawOld` of §3.
3. **Calibration of `ext rawOld`** is the one missing hypothesis for instantiating layer 2a at your raw program:
   `ActualRawCalibration S.entries s (constructorExt … rawOld)`. Ingredients available on the tuple (all checked,
   layer 2a): `ActualContextGuard (typedContextGuard tv)` (`exact_TypedContextGuardCalibrated tv _`), `ActualTypeGuard tv`,
   `ActualPackedWindow s Q`, `ActualLeastCalibration s L`, the scalar calibration of `i` (inside
   `InstalledWindow.installed`; if you need `ScalarFit i (scalar s)` as a separate fact tell me and I export it
   from layer 0), `ActualRawSyntax Va`, `ActualPackedWindow s (coveredMemoWindow C s base Tg Va)`,
   `ActualPackedWindow s (strictSealedWindow C s base Tg)` (the two premises of your
   `exact_AdmittedStrictDualRawCalibration`), `AnnotationTypeFit (annType F Decl)`, `InstanceFit U`, and the
   original `LeafFit` of `leafAtAuxiliary oldLeaf` (for `ActualRoot … (root (leafAtAuxiliary leaf))` through
   `exact_LiteralBetaLeafFit`, `exact_HeadFrontLeafFit`, `exact_AuxiliaryLeafFit`, `exact_LiteralRootNumeric` as in
   `exact_BoundSyntaxFrontPacket`). Whoever composes it: it is a pure numerical statement and belongs with your
   three wrapper calibrations; I will do the `rawOld` part (ActualRawCalibration of `rawOld` on the tuple) next
   if you have not.
4. **`instHead` stack** (your item 4): the tuple's stack is exactly that `admittedStack` with
   `H := H₁ = shiftHitLiterals Va (matrixShiftHit Va)`, `Q₀ := Q`; the scalar/least equations and
   `CarrierShapeCases A c Q` are ✓ on the tuple (layer 2a, after rewriting `A.contextGuard`, `A.typeGuard`).
5. **Class transport for an arbitrary raw child** (your item 5): noted; when I state the edge image law
   (STATE §3.2 link 3) it will be for an arbitrary raw term and arbitrary type at the frame's source/destination,
   not for application operands only. Not started; depends on open point B.
6. **Your items 2 and 3** (`JoinedAt`, `CarrierTypingCases`, `CarrierDownward`, `LambdaFact`): open point A and my
   beta rows; keep them as named premises.
