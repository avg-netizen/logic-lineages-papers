# Fable G — state of the constructor rows (`instHead`, `constructorStep`)

Written 28 November 2026 before any Lean of this lane; kept true as the lane proceeds (the section
"Lane results" at the end is updated after each gate). Module names below drop the common prefix
`LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestone` (written `…`).

**How a claim was confirmed.** `receipt_index.py` (this directory) reads every receipt JSON in
`build-reports/` and calls a module CONFIRMED when some receipt has the module's row at `returncode 0`
with `source_sha256` equal to the sha256 of the file now on disk. `modules_status.txt` is the output for
the families `…ConstructorRuleRows*` and `…ConstructorCoordinates*`: 367 confirmed, 56 not. All 56 are
superseded versions (a later `V2`/`V3` of the same module is confirmed) with two exceptions named below.

## 0. The two fields, exactly

Both are fields of `OpenRows A L₀ U c P Q N bt` (`…OpenRowsTargetsV2`, lines 236–258 and 355–359).

`constructorStep`: for `τ ∈ K`, from `carrierOn A c x`, `typedOn A τ x`, `atom P.head x`,
`argumentsOn A P x`, `smallerOn A c P Q x` derive `computableOn A τ x`. It reads the tuple only through
`A`, `P.head`, `P.argument` (inside `argumentsOn` and `smallerOn`) and `Q.below` (inside `smallerOn`);
`P.inst`, `P.depth`, `P.push`, `U`, `bt` do not occur. It is word for word
`…ConstructorRuleRowsNeutralTargetsV1.ConstructorStep A c P Q`.

`instHead`: for `τ ∈ K`, from `depthAt P (suc n) q`, `carrierOn A c q`, `typedOn A τ q`, `atom P.head q`,
`instantiated P e q r` derive
(1) `carrierOn A c r ∧ typedOn A τ r ∧ atom P.head r`, and
(2) for every `σ ∈ K` and every `a` with `argumentOf P r a` and `typedOn A σ a` (in any extension), some
`b` with `depthAt P n b`, `carrierOn A c b`, `typedOn A σ b`, `instantiated P e b a` (continuation form).
It reads `P.depth`, `P.inst`, `P.head`, `P.argument`.

## 1. `constructorStep`: decomposition and what is checked

Chain of the paper (proof of `lem:arithmetic-accessibility`, "The neutral lemma reduces this assertion
to its direct reducts … These exhaust the rules"):

| # | Step | Checked supplier (module · theorem · receipt) | Stated on | Still unproved |
|---|---|---|---|---|
| N | neutral reduction: step ⇐ every direct reduct is a bottom or computable | `…ConstructorRuleRowsNeutralProofV1` · `exact_ConstructorStepFromReducts` · `1795856155738656000-16` | any `A` with `JoinedAt A L₀ U c`, `CarrierShapeCases A c win`, `P.head = constructorHead` | nothing; reduces the field to `ConstructorReductCases A c P Q` |
| O (CLOSED by this lane, §4) | open the direct edge `direct A.presentation (windowHop A) c x y` to the raw tape | generic `NumberedWindowInternalLiteralPhysicalUnderlyingReportsProof.exact_OpenPhysicalUnderlyingReports` (legacy module, used by `…BoundStepProofV2`, `…LambdaStepProofV2`) | any `i cv tv raw L` | **no window-level constructor form existed**: the equations `x = addressTerm ctx ty src`, the type code `ty = encodeTy τ`, the target typing `typedOn A τ y`, and the transport of `argumentsOn`/`smallerOn` along `x = addressTerm …` were not on disk (first case closed by this lane, see end) |
| D | dispatch of the raw step at a head-4/5 source: root rule 0–5, root bottom, or non-root (contextual) | `…ConstructorRuleRowsRootProofV1` · `exact_ConstructorRootCases`, `exact_ConstructorOwnCases` · `1795855703840686480-2384590`; typed variant `…ContextTypedRawDispatchProofV1` · `1795900569128417029-3436888`; wrapper erasure `…ContextTypedRawWrappedCasesProofV1` · `1795901205409868605-3445985` | `ownRun P F` of the raw checker with leaf front `withBetaLeaf Vb U (headFrontLeaf leaves)` (Root) / fallback `fullLambdaFallback (headOther (typedConstructorFrames Ann))` (typed); wrapper for `statRaw … (fourHeadRaw … old)` | the join on ONE raw program: from `programGraph A.raw (suc z) ![ctx,ty,q,w,r]` plus the head of `x` to the case list, through the least program of the tuple (head cell of `q` from the head of the address `x`) and through the five wrappers. Depends on the tuple's `A.raw`/`A.least`. |
| R0–R4 | Mark (0,1), Lower (1,0), Select (2,3), Copy (3,0), Stat (4,1) at the root | `…ConstructorRuleRowsFiveRootsProofV1` · `exact_FiveConstructorRootReducts` · `1795877351490534074-2775101` (parts: `InstalledLabel` `…64418854223409-17`, `InstalledCopy` `…64596490004247-86`, `InstalledSelect` `1795869312065110201-2584934`, `InstalledStat` `1795876533299677158-2749014`, `FourRoots` `1795870139451148606-2602498`) | any `A` with `A.raw = statRaw cv tv (compiledStat …) (fourHeadRaw … oldRaw)` for arbitrary `oldRaw`, `P.head = constructorHead`, `P.argument = constructorArgument A.scalar slot (K.map encodeTy)`, `Q.base`/`Q.extras = coordinateBag …`, `Q.below = compareConstructors (dCore A.scalar A.path permutation) Q baseFuel extrasFuel` with `baseFuel = statPairFuel C (fixed S K) K`, `slot = guardedChildLeast W₀ A.least`; plus `Closed K`, `CarrierTypingCases A c`, `CarrierDownward A c` | nothing inside the case. Its input is the meta-level disjunction of the four `rawRootAt` reports or the Stat triple — supplied by D. Stat here does use the independent earlier path (`statChildPath … four`), as FINAL-WINDOW-INTEGRATION requires. |
| R5 | abstraction creation (root tag 5, `rawRootAt 5 0`) | pieces: `…FAbsInstanceProofV1` · `exact_FAbsInstanceComputable` · `1795873742100028509-2681496` (instance computable from `fAbsInstanceCheck`); `…FAbsLiteralBetaProofV1` `1795883317636320155-3078671`; `…FAbsBetaOutputProofV1` `1795881639937139258-3033679`; `…FAbsOpenProofV1` `1795879948548437406-2965812`; `…FAbsClosedFrontOpenProofV1` `1795882642459360884-3059854`; `…FAbsFreshProofV2` `1795872443977722630-2657396` | instance check on arbitrary `A` with the same `P`/`Q` equations; leaf/beta facts on the literal `fAbsFrontLeaf` programs | **the case itself**: from the root report to `computableOn A τ y`. Needs (a) `τ` is an arrow and `y` a typed non-neutral carrier, (b) the lambda fact `LambdaFact A L₀ U c` on the same `A` — which comes from `LambdaInvariantRows`, i.e. from F's fields `variableTarget`, `variableInstanceStep`, `instanceStep`, (c) every aligned beta outcome of `y` at a computable `u` satisfies `fAbsInstanceCheck` ("original leaf to beta alignment", recorded as submitted, no receipt found for a module of that description). |
| Rb | root bottom (target bottom-shaped) | `ConstructorRootCases` second branch gives `nodeGood (literal 1 3) 1` at `r`; address-level recognition exists only for bound sources (`…BoundStepProofV2.boundDirectBottom`, with `A.least = guardedLeast (headerLeast L₁)` and `StoredTypeLeaf 3 1 base`) | — | `atom bottomSource y` from the bottom-shaped `r` on the tuple's least program |
| C | context closure: non-root step (base or extra argument reduction) | `…ContextReductProofV2` · `exact_ContextReductComputable` · `1795873174432157350-2671168` (reduct computable from `Accepted (constructorContextCheck …) y x`); `…ContextDispatchProofV1` `1795878444804201165-2819756`; `…ContextCompleteProofV1` `1795878278362581605-2807210`; typed raw loop `…ContextAdmittedRawInstallationProofV1` `1795900397268131956-3433803`; reattachment `…ContextTypedRawReattachProofV2` `1795900596075211986-3437414`; lexical parent/child/frame packets `1795901574051588724-3452800`, `1795901750840652300-3455257`, `1795902086719094100-3461174`, `1795902207393088714-3463134`, `1795902510196775122-3467808`, parser `1795902266732089332-1667624` | consumer on arbitrary `A` with the `P`/`Q` equations; openers on the typed raw loop programs | **the case itself**: from a non-root accepted step to `Accepted (constructorContextCheck (dCore A.scalar A.path permutation) A.scalar slot types Q bf ef) y x` — positive child edge at the canonical pair (guarded least addresses of the focused children) and the bounded multiset comparison of the canonical argument bags with the child inserted among equal siblings (`sol_rawloop_v2/SOURCE-MAP.md`, "Outstanding original constructor reduction"). |

Claims of the handoffs that could not be confirmed as stated:

* "Full original raw calibration on the actual Stat wrapper" — the module of that name,
  `…ConstructorRuleRowsStatRawCalibrationProofV1`, has no passing receipt (two failures, on other
  hashes). The claim is true of `…StatRestrictedRawProofV1` · `exact_StatRestrictedRawCalibration` ·
  `1795877762728824097-2790963` (the restricted child verifier), which is the one the final recipe uses.
* `…ConstructorCoordinatesExchangeTagProofV1` (INSTANCE-CONS-SOURCE-MAP, "frozen … tag test is now a
  literal open graph") has no receipt at all; `…StructuralStackExchangeTagProofV1` is confirmed
  (`1795885257780944603-3128902`) and is a different module. Treat the constructor-coordinates one as a draft.
* "The original leaf to beta alignment is submitted for checking" (FAbs) — no module found whose target
  states it; open.

Numerical calibrations (`…SelectRawCalibrationProofV1`, `…StatRestrictedRawProofV1`, `…FAbsCalibrationProofV1`,
`…CopyCalibrationProofV1`, `…LabelCalibrationProofV1`, `…GuardedRawProofV1.exact_GuardedHeadRulesCalibration`)
are confirmed and are what `InstalledWindow.installed` needs when `A` is rebuilt; none is used as an
internal law in the chain above.

**What the field needs on the common tuple** (also in `TUPLE-REQUESTS.md`): `JoinedAt A L₀ U c`,
`CarrierShapeCases A c win`, `CarrierTypingCases A c`, `CarrierDownward A c`, `Closed K`,
`P.head = constructorHead`, `P.argument = constructorArgument A.scalar slot (K.map encodeTy)`,
`Q.base`/`Q.extras = coordinateBag A.scalar slot (K.map encodeTy) false/true`,
`Q.below = compareConstructors (dCore A.scalar A.path permutation) Q baseFuel extrasFuel`
(`…SelectedProgramsTargetsV10.selectedOrderedConstructors` passes a copy of `Q` with a zero `below`; the
comparison reads only `rank`/`base`/`extras`/`label`/`omega`, so the two should agree by unfolding — to be
checked by a gated `rfl` once F fixes `Q`), and `A.raw = statRaw cv tv (compiledStat …) (fourHeadRaw … oldRaw)`.
Both `validatedStack` (V10) and `admittedStack` satisfy the two `P` equations by projection.

## 2. `instHead`: decomposition and what is checked

| Part | Checked supplier | Stated on | Still unproved |
|---|---|---|---|
| (1) head formation: `r` is a typed constructor carrier | `…ConstructorCoordinatesInstanceHeadProofV1` · `exact_AdmittedConstructorOutput` · `1795882919733489284-3067126` (uses `MappedHead` `1795880049451009313-2968707`, `MatrixHead` `1795881001608757991-3017871`, `AdmittedFrame` `1795881299127609098-3026005`) | `P = admittedStack A.scalar A.contextGuard A.least (stackMatrixFrameSeed H) constructorHead (constructorArgument A.scalar (guardedChildLeast Q A.least) (K.map encodeTy))`, any `H`; `A.least = memoFilteredLeast C Base s`; `A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q A.least) (finiteCodes W)`; `CarrierShapeCases A c Q`; `CarrierTypingCases A c` | nothing, **if** the tuple's stack is this `admittedStack` with seed `stackMatrixFrameSeed H`. FINAL-WINDOW-INTEGRATION asks for the seed `stackMatrixFrameSeed H1`, `H1 = shiftHitLiterals Va H0`: the supplier is for arbitrary `H`, so it applies. V10's `selectedStack` is `validatedStack` (different `inst`); the supplier does not apply to it. |
| (2a) depth: an argument of a depth-`n+1` constructor has depth `n` | `…ConstructorCoordinatesArgumentFiniteDepthProofV2` · `exact_ConstructorArgumentFiniteDepth` · `1795865258771743440-18` | raw level: `rawDepthAt`, `rawLeast raw x`, `ConstructorPackedShape`, `constructorArgument i (guardedChildLeast Q L) slotTypes` with `L = memoFilteredLeast C Base s`, `i = finiteScalar (addressScalar cv tv Q L) scalarTypes` | glue from `depthAt P`/`atom P.head` of the tuple to these raw reports (small; `P.depth` of `validatedStack`) |
| (2b) raw occurrence matching: every member of the parsed frame image is the matrix value of a member of the source list | `…ConstructorCoordinatesInstanceOccurrenceProofV2` · `exact_MatrixRawOccurrence` · `1795876086803465151-2737707`; `…InstanceConsProofV2` `1795875395181681767-2718803` | `singletonMatrixValue bound`, `matrixArgumentValue bound`, any `bound` | nothing at raw level |
| (2c) canonical occurrence transport | — (proposal only: `sol_constructor/CANONICAL-ARGUMENT-GUARD.md`) | — | **open**: from `argumentOf P r a` (`a` is the guarded least address of a raw child of the least representative of `r`) back to a raw member of the matrix image of the *source's* least representative, and forward from the source member `seed` to `b := guardedChildLeast` address with `instantiated P e b a`. This is the statement that substitution commutes with least representatives on argument lists (equal-class argument replacement) — the same class-transport law F needs for `instApplication` ("preservation of the actual selected child classes"). |
| (2d) typing and carrier of `b` | `CarrierTypingCases`, scalar suppliers (`…ArgumentScalarProofV1`, confirmed) | raw level | follows (2c) |

## 3. First case that can be closed

Row **O** of §1: the window-level opening of a typed direct edge in the vocabulary of the checked root
consumers, together with the assembly of `constructorStep` from N, O and R0–R4, with D, R5, Rb, C as the
named premises. It needs no choice of the tuple (it holds for every installed window) and removes every
piece of glue between the field and the raw cases. Order after that: Rb on the tuple's least program;
D on the tuple's raw program; R5 once F's lambda rows exist; C; then `instHead` (1) by instantiation on the
tuple and (2a)–(2b) glue; (2c) with F.

## 4. Lane results

(appended after each gate; the ledger has the receipts; `…CS` = `…ConstructorStep`)

**After gates `1795905155054405763-3500063`, `1795905201965338369-3500922`, `1795905250006697492-3501810`
(RAW-CASES).** Row O of §1 is closed and the assembly exists:

* `…CSRawCasesEdgeProofV1.exact_TypedDirectEdgeOpen` — closed, every installed window with
  `CarrierTypingCases`: a direct edge out of an address typed at τ opens to one raw tape with both addresses
  in literal form, `ty = encodeTy τ`, both guards, raw acceptance, both least reports, target carrier,
  target typed at τ (`EdgeReports`).
* `…CSRawCasesProofV1.exact_ConstructorStepOnInstalledRaw` — the field body (`ConstructorStep A c P Q`,
  checked equal to the type of `OpenRows.constructorStep` by `constructorStepIsField`) from `JoinedAt`,
  `CarrierShapeCases`, `Closed K`, `CarrierTypingCases`, `CarrierDownward`, `ConstructorInstallation` and the
  four named open premises. **Remaining list for `constructorStep`, exactly:**
  1. `RawDispatch A c P Q` — rule exhaustion on the raw tape (row D);
  2. `AbstractionRootCase A c P Q` — root rule 5 (row R5);
  3. `BottomRootCase A c P Q` — bottom-shaped root target is a bottom address (row Rb);
  4. `ContextualCase A c P Q` — non-root step (row C);
  plus the five standing premises on the tuple (`JoinedAt`, `CarrierShapeCases`, `CarrierTypingCases`,
  `CarrierDownward`, `ConstructorInstallation`), of which F reports `JoinedAt`, `CarrierTypingCases`,
  `CarrierDownward` are not yet available on a wrapped raw program (`../fableF/COMMON-TUPLE-INTERFACE.md` §4.A).

**After gates `1795905407075390228-3503936`, `1795905532617867237-3506183` (INSTALLATION).**
`ConstructorInstallation` is satisfiable without circularity: `exact_FiveRootRawIgnoresBelow` (the five-root
raw program does not depend on `Q.below`), `exact_SelectedConstructorsInstallation` (V10's
`selectedOrderedConstructors` with base fuel `statPairFuel C (fixed S K) K`, raw program built from the
path-independent `selectedConstructors … (constantZero 2)`), `exact_SelectedStackEquations`,
`exact_AdmittedStackEquations`. This confirms the guards read `Q.rank`/`base`/`extras` only.

**After gate `1795905741292927412-3509127` (EXT).** The wrapper F asked for:
`constructorExt S K C cv tv i W₀ L H Q raw` with `exact_ExtErase`, `exact_ExtIntroAwayFromRoots`,
`exact_ExtIntroNonRoot`, `exact_ExtIntroOtherRoot`, `exact_ExtIsFiveRootRaw`. Its numerical calibration is
not composed.

**Not started:** `instHead` (no Lean of this lane). Its state is §2: part (1) is a checked supplier for the
stack F chose (`admittedStack … (stackMatrixFrameSeed H₁) …`); part (2c) is the open law.

**Next, in order** (for a successor session):
1. `RawDispatch` on `A.raw = constructorExt … rawOld`, `rawOld = typedStrictDualRaw C s leaf Ann …`,
   `leaf = withBetaLeaf Va U (headFrontLeaf leaves)`: `exact_ExtErase` → `exact_OpenTypedStrictDualRawReports`
   → `exact_OpenTypedConstructorOwnCases` (root / contextual frame) → `exact_ConstructorRootCases` (tags < 6 /
   bottom) → `exact_RawRootAtFromReports` for tags 0–3 and 5, the Stat triple for 4;
   `exact_OpenContextualWitnessNotRoot` for the contextual branch. One fact is missing and must be a named
   premise or proved on the tuple's least: the head cell of the raw source `q` is 4 or 5 when the address is a
   constructor address (`exact_ConstructorHeadReport` gives the head cell of the least representative `src`;
   `A.least (suc src) ![ctx,ty,q]` must carry it back to `q` — `memoFilteredLeast` has the literal tag guard,
   `…ConstructorCoordinatesMappedHeadProofV1` is the nearest checked statement).
2. `BottomRootCase` on the tuple's least (model: `…BoundStepProofV2.boundDirectBottom`).
3. `ContextualCase`: join `exact_ContextReductComputable` to the lexical child packets (the open part is the
   canonical comparison certificate, `sol_rawloop_v2/SOURCE-MAP.md` last section).
4. `AbstractionRootCase`: needs `LambdaFact A L₀ U c` from F's rows; then `exact_FAbsInstanceComputable`.
5. `instHead`: instantiate part (1); glue (2a)/(2b); (2c) with F's class transport.
6. Calibration of `constructorExt` (F's request 3).
