# Fable C — induction scaffolding lane — ledger (append-only)

Lane directory: `verification/local-fable-trio-2026-11-27/fableC/`. Rules: `../BRIEF.md` (with the
23:50 addendum: compiler = `bash verification/remote-thinkpad/tp.sh gate MODULE…` from ROOT).
All stamps are `date` output (UTC−6).

- 2026-11-27 23:41 Session start. Read in full: `BRIEF.md` (with addendum),
  `fableB3/TYPED-COMPUTABILITY-MAP.md`, `fableB3/LEDGER.md` (tail), `root/LEDGER.md` (tail: B3's eight
  modules passed on the ThinkPad, receipts `1795844303564862843-2256027`,
  `1795844320479972353-2256537`, `1795844347051896075-2257139`), the printed proof
  (`ordinals.tex` 79–186), `codex-lambda-prefix-handoff.md`, the external templates
  `PM/NumberedWindowStructuralComputability{Targets,Proof}`, `…StructuralEnvironmentProof`,
  `…StructuralLambdaProof`, the frozen `NM/P16…TypedRowsTargetsV2` and its proof, and the J-pattern
  modules `NM/ConditionalJ{Union,Singleton}{Targets,Proof}`.
- 2026-11-27 23:54 **Representation settled** (details in `S1-SOURCE-MAP.md`): a stack is a code used only
  through three program graphs (`instantiated`, `pushed`, the numeral `empty`); "computable
  arguments" is the object formula `environment` = the external template's `Environment`
  (every bound-variable address typed σ is sent to an address computable at σ; finite conjunction
  over the window's types). Induction = natural induction on a depth bound for the
  *uninstantiated* address (`depthAt`), stack quantified inside the invariant.
- 2026-11-27 23:54 Targets frozen: `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2.lean`,
  sha256 `5f6588a92cb05935a496bcb0011bc7ece59048b77869482c3bd52fffca3c24c0`
  (`StackPrograms`, `depthAt`, `instantiated`, `pushed`, `argumentOf`, `conjunctionOf`,
  `environment`, `argumentsComputable`; `SubstitutionInduction` (S1); rows `SubstitutionRows`;
  `DirectPreservesType`, `BetaTargetTyped`; statements `BoundVariablesComputable`,
  `SubstitutionInductionFromRows`, `TypedComputabilityFromSubstitution`,
  `NeutralReductsFromSubstitution`, `LambdaInstancesFromSubstitution`).
  **Gate 1 PASS** (ThinkPad): receipt `1795845250237846343-2264761`, module
  `…SubstitutionInductionTargetsV2` (definitions only; first attempt).
- 2026-11-28 00:00 Gate 2 **FAIL** receipt `1795845558915257923-2267724`, module
  `…SubstitutionInductionSyntaxV2`: name resolution only (`Term` resolved to the source-term
  type of an enclosing namespace). Repaired by qualifying `FirstOrder.Language.Term.var/.subst`
  and `ID1Completion.InternalCalculus.Term`; no statement changed.
- 2026-11-28 00:00 Gate 3 **PASS** receipt `1795845594746007817-2268299`, module
  `…SubstitutionInductionSyntaxV2` (substitution/renaming laws of the new formula families and
  of the invariant `claim`; `environmentApply`, `claimApply`; finite conjunctions). Standard
  axioms on the three printed theorems.
- 2026-11-28 00:04 Gate 4 **PASS** (first attempt) receipt `1795845856362495947-2271089`, module
  `…SubstitutionInductionProofV2` (sha256
  `929e72d64403a395e6a93539f570bf6f09f8101b4326423b017d68880ea4ba06`; Syntax
  `82542202e542f16ff18705eac03f9cb960e39eab06b1e69a3c98bf3bd2ca3a3d`; Targets unchanged
  `5f6588a9…24c0`): `exact_BoundVariablesComputable` (N4 from `boundNeutral`, `boundStep`),
  **`exact_SubstitutionInductionFromRows` (S1 from `SubstitutionRows`, by `natInduction` on the
  depth bound)**, `exact_TypedComputabilityFromSubstitution` (S1 at the empty stack ⟹
  `TypedCarrierComputability`), `exact_NeutralReductsFromSubstitution` (+ `DirectPreservesType`),
  `exact_LambdaInstancesFromSubstitution` (+ `BetaTargetTyped`). All five:
  `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx`. Evidence
  `S1-SUBSTITUTION-INDUCTION-EVIDENCE.json`.
- 2026-11-28 00:05 Targets frozen: `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneFrontSubstitutionTargetsV2.lean`,
  sha256 `0be86f9467dfcb27e3cdb28fa8aa85cda4beb1f6afb5a776505e958d81663ca7` (`FrontLiteralWindowSubstitution`: B3's `FrontLiteralWindowRows` word for word,
  script-generated, plus the conjunct `∀ P, SubstitutionRows A L₀ U c P → AllTerms A c`).
  Proof `…FrontSubstitutionProofV2` sha256 `e3deee48330c98b555ea60d0014b768c9fbb3810f108c105b2942591902f6d66`.
  **Gate 5 PASS** (first attempt) receipt `1795845923504551736-2271924`, modules
  `…FrontSubstitutionTargetsV2`, `…FrontSubstitutionProofV2`:
  `exact_FrontLiteralWindowSubstitution`, standard axioms. Evidence
  `FRONT-SUBSTITUTION-EVIDENCE.json`.
- 2026-11-28 00:51 **Resumed after an account-limit stop** (root's notice). State check: no Lean file of this
  lane was started after gate 5; every lane module on disk has a passing receipt
  (`…SubstitutionInduction{Targets,Syntax,Proof}V2`, `…FrontSubstitution{Targets,Proof}V2`).
  Written after gate 5 and before the stop, documents only: `S1-SOURCE-MAP.md`,
  `REMAINING-PREMISES.md` (first version). No draft without a receipt exists. Next: item 3
  (B7's invariant as an internal derivation from named rows), then `CarrierMatching`, then H2.
- 2026-11-28 00:51 Plan for B7 (`LambdaReducts`), fixed before writing: the printed induction is on
  `I` of the body instance at a variable, not on `I` of the lambda (map row B5 notes that
  `I(λ.V)` is circular before the induction). Invariant on the instance `w`:
  ψ(w) := ∀x ∀u (typed non-neutral carrier x, free-variable carrier u, `w` the beta target of
  `x` at `u`, object instance premise of `x` → C(x)). The beta-target relation enters as a
  program graph parameter with two bridging rows to the `BetaOutcomeAt` format.
- 2026-11-28 00:56 Targets frozen: `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneLambdaInvariantTargetsV2.lean`,
  sha256 `9541f84aba20303e3d8ad9d4a55dce37bbaa5f44d8e3d1395247ba09d8285cb8` (`betaTarget`, `instancesFormula`; rows `LambdaInvariantRows`:
  `outcomeTarget`, `targetOutcome`, `targetTyped`, `variableTarget`, `lambdaStep`,
  `variableInstanceStep`, `instanceStep`, `downward`; statements `ObjectLambdaFactFromRows`,
  `LambdaReductsFromRows`). **Gate 6 PASS** (first attempt) receipt
  `1795848966569474444-2300677`, modules `…LambdaInvariantTargetsV2`,
  `…LambdaInvariantSyntaxV2` (sha256 `f24fd56a7846c974854e7620ac00a5ff2fda4e59e298ba62cf732b0cdb73e5c1`; `psi`, `descend`, `psiShape`, block and
  disjunction rules; standard axioms). Proof module not written yet.
- 2026-11-28 00:59 **Gate 7 PASS** (first attempt) receipt `1795849173935560846-2302524`, module
  `…LambdaInvariantProofV2` (sha256 `c319e77d8af8a47f688c1da2069a9d1a1eae6c5afcc31e90a677e12cded50243`): **`exact_ObjectLambdaFactFromRows`** (B7 with the
  instance premise as the object formula `instancesFormula`, by slice induction on `I` of the
  instance at a variable) and **`exact_LambdaReductsFromRows`** (the frozen open row
  `LambdaReducts` from `LambdaInvariantRows` + guard equation + joined rules). Standard axioms,
  no `sorryAx`. Evidence `B7-LAMBDA-INVARIANT-EVIDENCE.json`. So field 16 of `SubstitutionRows`
  is now a consequence of one program (`bt`) and eight named rows.
- 2026-11-28 01:02 Targets frozen: `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneCarrierDownwardTargetsV2.lean`,
  sha256 `63e2bd5dd769d122bd20362eaeae2f1ad7ad22d2e370b255cecf1b79fb7e6b37` (`CarrierMatching` = M1 with the carrier premise, named; `CarrierDownward`;
  `CarrierDownwardFromMatching`). **Gate 8 PASS** (first attempt) receipt
  `1795849324508887799-2304370`, modules `…CarrierDownwardTargetsV2`,
  `…CarrierDownwardProofV2` (sha256 `b28d3e7de26e55ffeb08140146ec4392124e55cc18c3584d34faaf114f15f7bd`): **`exact_CarrierDownwardFromMatching`** — N7 on
  carriers (downward closure of computability at every type, no typing premise) from
  `CarrierMatching` and the joined rules, by induction on the type. Standard axioms. Evidence
  `N7-CARRIER-DOWNWARD-EVIDENCE.json`. `CarrierDownward A c` implies field `downward` (16h) of
  `LambdaInvariantRows` verbatim (drop the typing premise). `CarrierMatching` itself: not
  attempted yet.
- 2026-11-28 01:08 (For the record: `…CarrierDownwardTargetsV2` sha256 `63e2bd5dd769d122bd20362eaeae2f1ad7ad22d2e370b255cecf1b79fb7e6b37`.)
- 2026-11-28 01:08 Root's notice received: `arrowClosed` is a theorem on closed windows
  (`…ArrowClosedProofV2.exact_ArrowClosedOfClosed`, receipt `1795849663095740328-2308734`);
  reference window is now Fable D's `exact_ShapeLiteralWindowRows` (receipt
  `1795849187679720321-2302992`), which carries the conjunct
  `∀ P, SubstitutionRows A L₀ U c P → AllTerms A c`; `boundNeutral` is `exact_BoundNeutral`
  (receipt `1795849333874764155-2304989`) when `P.bound = atomSource 1 2`; Fable D2 continues
  the programs lane and reads `REMAINING-PREMISES.md`. Recorded there (root's statements; the
  three module files exist on disk, their proofs were not re-read by this lane).
- 2026-11-28 01:08 Targets frozen: `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneConstructorInductionTargetsV2.lean`,
  sha256 `86f3d126a9c94be8aadfcb55dbe21e4805a943e3877f5527029d00defbf68510` (`ConstructorPrograms`; `rankIs`, `baseOf`, `extrasOf`, `labelBelow`,
  `lexBelow`, `typedComputable`, `layer`, `smaller`; rows `ConstructorRows`; `ConstructorFact`
  = field `constructorFact` of `SubstitutionRows`; statement `ConstructorFactFromRows`).
  **Gate 9 PASS** (first attempt) receipt `1795849718984752525-2309461`, module
  `…ConstructorInductionTargetsV2` (definitions only). **The proof of
  `ConstructorFactFromRows` is NOT written**: on root's advice (context length) this lane stops
  at this clean point instead of starting the four-layer induction. The proof plan, layer by
  layer with the formula families and the lemmas to reuse, is in `H2-SOURCE-MAP.md`.
- 2026-11-28 01:10 Consistency check: for each of this lane's eleven modules the source on disk has the
  sha256 recorded in its passing receipt (return code 0); none contains `sorry`, `axiom` or
  `native_decide`. `REMAINING-PREMISES.md` rewritten to the current state (its history section
  keeps the earlier steps); `H2-SOURCE-MAP.md`, `B7-SOURCE-MAP.md`, `S1-SOURCE-MAP.md` written.

## State and next (hand-back, 28 November 01:12)

Gated (all first-attempt passes except gate 2, a name-resolution repair; standard axioms):

| Result | Module (`P16…`) | Receipt |
| --- | --- | --- |
| S1 `exact_SubstitutionInductionFromRows`; N4 `exact_BoundVariablesComputable`; `exact_TypedComputabilityFromSubstitution`; `exact_NeutralReductsFromSubstitution`; `exact_LambdaInstancesFromSubstitution` | `SubstitutionInductionProofV2` (+ `…TargetsV2`, `…SyntaxV2`) | `1795845856362495947-2271089` |
| `exact_FrontLiteralWindowSubstitution` | `FrontSubstitutionProofV2` (+ `…TargetsV2`) | `1795845923504551736-2271924` |
| B7 `exact_ObjectLambdaFactFromRows`, `exact_LambdaReductsFromRows` | `LambdaInvariantProofV2` (+ `…TargetsV2`, `…SyntaxV2`) | `1795849173935560846-2302524` |
| N7 `exact_CarrierDownwardFromMatching` | `CarrierDownwardProofV2` (+ `…TargetsV2`) | `1795849324508887799-2304370` |
| statement only: `ConstructorFactFromRows` | `ConstructorInductionTargetsV2` | `1795849718984752525-2309461` |

Not done: the proof of `ConstructorFactFromRows` (H2/H3, four nested inductions; plan in
`H2-SOURCE-MAP.md`); `CarrierMatching` (N7's arithmetic; not attempted). No ungated Lean draft
exists.

Next, in order: (1) write the constructor induction per `H2-SOURCE-MAP.md` (a Syntax module
then a Proof module; all machinery is in this lane's gated modules); (2) `CarrierMatching` from
the suppliers of map row N7; (3) split the row `step` of `ConstructorRows` into the eight rule
cases of H1 once the explicit rule programs exist; (4) assemble field `shape` from Fable D's
`CarrierShapeCases`/`GroundNotLambda` with D3 and a choice of `depth`.
