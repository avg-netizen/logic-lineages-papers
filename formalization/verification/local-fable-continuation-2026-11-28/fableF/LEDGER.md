# Fable F ledger — common tuple and structure/beta rows (append-only; times UTC-6 from `date`)

- 16:13 Lane directory created. Read BRIEF.md, three-sol HANDOFF.md, FINAL-WINDOW-INTEGRATION.md,
  FINAL-WITNESS-RECIPE.md, SAME-A-BETA-INTEGRATION.md, sol_classes_v2/HANDOFF.md. No Lean run yet.
- 16:27 Scratch tools written in this directory (read-only on the repo): `receipt_index.py` → `receipt_index.json`
  (module → rc-0 receipt for the CURRENT source sha256; 1946 Paper16 modules, 1694 with a current-sha rc-0 row,
  252 without), `rc.py REGEX` lookup, `module_families.txt`. Two read-only Explore sub-agents started for the
  supplier survey of the five rows (results go into STATE.md after spot checks against receipts).
- 16:27 FROZEN target (layer 0 of the common tuple, generic typed-context installation):
  `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneCommonTupleInstallTargetsV1.lean`
  sha256 d9b724185c4339e491d1710502abd9efc44116b76166cbf7558a57d1f4976e13 (`TypedContextPacket`, `TypedContextInstallation`).
  Source map: `COMMON-TUPLE-INSTALL-SOURCE-MAP.md`. Proof draft `…CommonTupleInstallProofV1.lean`
  sha256 4d2563afb0134090421ab8c8587b0b4c9c28333fc49f77805c7b78172197a9c1, not yet gated.
- 16:27 GATE 1 (log `gate-001.log`): REFUSED before any compile, no receipt: `check.py` "Cannot identify external cached
  import: LogicLineages.PersistentMarking.NumberedWindowOriginalFixedSettingsProof" — that module exists only as the
  `NativeModule` twin. Import paths corrected in both of my modules (four twins: OriginalWindowTargets,
  OriginalWindowChecks, FixedSeedCoverageProof, FixedSettingsProof); statements unchanged. Pre-correction copies kept in
  `../drafts/fableF/`. Because no compile had happened, the freeze is re-recorded at the corrected source:
  TargetsV1 sha256 8be55c2dc1ab5b410a924d2b93ead7a2db2a13391e57817d047b469cc552614e,
  ProofV1 sha256 2e957ca7d9a7a41e8d50b900233960c47aa979ec1ec2b51d040a8560aa586f0b.
- 16:28 GATE 2 PASS, receipt **1795904886029527881-3497075** (log `gate-002.log`):
  `…CommonTupleInstallTargetsV1` rc 0 (2.2 s, source sha256 8be55c2dc1ab5b410a924d2b93ead7a2db2a13391e57817d047b469cc552614e — this is the frozen hash),
  `…CommonTupleInstallProofV1` rc 0 (1.9 s, sha256 2e957ca7d9a7a41e8d50b900233960c47aa979ec1ec2b51d040a8560aa586f0b).
  `exact_TypedContextPacket`, `exact_TypedContextInstallation`: axioms [propext, Classical.choice, Quot.sound].
  Evidence: `COMMON-TUPLE-INSTALL-EVIDENCE.json`. This is layer 0 only (generic installation with
  `typedContextGuard`, arbitrary calibrated window/least/raw); no OpenRows field.
- 16:34 `COMMON-TUPLE-INTERFACE.md` v1 written for lane G (expressions of the tuple, the `ext` contract asked of G,
  open points A/B/C). G's `STATE.md` read; no `TUPLE-REQUESTS.md` yet.
- 16:34 Both survey sub-agents returned; cited suppliers spot-checked with `rc.py` (all OK at current sha).
  `STATE.md` written (job 1). Findings beyond the handoffs: (A) every raw-reading supplier is stated for the
  literal unwrapped raw program; (B) class transport and lambda/bound exchange suppliers are for two different
  exchange programs inside `Base`; (C) K1 and `pushBound` are for the uncoherent base; `variableTarget`'s
  Fresh premise is already checked for the tuple's `Q`/`U`; no `HeadSyntaxFit` witness on disk; no frozen
  statement of the singleton interchange policy.
- 16:34 FROZEN target (layer 1): `…CommonTupleLexicalFitsTargetsV1.lean` (`LexicalFits`), sha256 ff30bc57e7e7957af6d8a16616c5026bef659f704a2c1611405a46e206b6c4be
  (not yet compiled; if the first compile needs an import/open correction the hash will be re-recorded as for gate 1).
  Source map: `COMMON-TUPLE-LEXICAL-FITS-SOURCE-MAP.md`.
- 16:38 GATE 3 PASS, receipt **1795905439945191644-3504621** (log `gate-003.log`), first compile:
  `…CommonTupleLexicalFitsTargetsV1` rc 0 (2.2 s; sha256 ff30bc57e7e7957af6d8a16616c5026bef659f704a2c1611405a46e206b6c4be = the frozen hash recorded above),
  `…CommonTupleLexicalFitsProofV1` rc 0 (3.3 s, peak RSS 1.35 GiB; sha256 c1c9915f08277a3953cf5d25f98993d52ea91da7a8d1975b7701843e50e4996a).
  `exact_LexicalFits`: axioms [propext, Classical.choice, Quot.sound]. Evidence `COMMON-TUPLE-LEXICAL-FITS-EVIDENCE.json`.
  Layer 1 only: calibrations + raw-free memo laws + `FreshRawInstance Q U` on the lexical expressions, for arbitrary
  calibrated `TV`, `HV`, measure fallback and exchange `X`. No OpenRows field.
- 16:38 Found on disk: `LogicLineages.PersistentMarking.NumberedWindowSyntaxProgramProof.headProgram : ∃ p, ∀ n, evaluate p (n ::ᵥ nil) = (headBit n).toNat`
  — this is `∃ HV, HeadSyntaxFit HV` (STATE §1.1 said none was on disk under that name; it exists under this one). To be used in layer 2a.
- 16:41 FROZEN target (layer 2a): `…CommonTupleRawFreeTargetsV1.lean` (`RawFreeTuple`), sha256 9e626a6c6e2d63b0cc86e031b85edffc495d1ce1c6d422dd9fa7a6aa03fdc464 (pre-compile; re-recorded if the
  first compile forces an import/open correction). Source map `COMMON-TUPLE-RAW-FREE-SOURCE-MAP.md`. Proof draft `…CommonTupleRawFreeProofV1.lean`.
- 16:42 GATE 4 FAIL, receipt 1795905678706642382-3508022 (log `gate-004.log`): `…CommonTupleRawFreeTargetsV1` rc 0 (frozen hash
  9e626a6c6e2d63b0cc86e031b85edffc495d1ce1c6d422dd9fa7a6aa03fdc464 stands); `…CommonTupleRawFreeProofV1` rc 1, single error
  "Unknown identifier finiteScalar" at the scalar equation (missing `open`). Failed draft kept in `../drafts/fableF/`.
  Six `open` lines added; no statement or proof step changed.
- 16:43 GATE 5 PASS, receipt **1795905764657150551-3509955** (log `gate-005.log`): `…CommonTupleRawFreeProofV1` rc 0
  (sha256 b351de37aecc1ab1104e7cb0b3f6bb0a0971685f310ae0e05e2c45de65c26d7a); targets cached from gate 4 at the frozen hash 9e626a6c6e2d63b0cc86e031b85edffc495d1ce1c6d422dd9fa7a6aa03fdc464.
  `exact_RawFreeTuple`: axioms [propext, Classical.choice, Quot.sound]. Evidence `COMMON-TUPLE-RAW-FREE-EVIDENCE.json`.
  Layer 2a: the raw-free part of the tuple for arbitrary calibrated exchange `X` and raw program. No OpenRows field.
- 16:44 Read `../fableG/TUPLE-REQUESTS.md` (G gates …3501810, …3509127): G's `ext` is
  `constructorExt S K C cv tv i W₀ L H Q raw` with `H = chosenH A.probes W`, erase and three introduction theorems
  checked; G asks layer 0 to export the probes before the raw program. FROZEN second forms (V1 kept):
  `…CommonTupleInstallTargetsV2.lean` sha256 e426d09ef2ce1f506c63f3da445233fd3d0984da491bcb9ca4ff57eec6606e59,
  `…CommonTupleRawFreeTargetsV2.lean` sha256 138821965d40ce46dedd5dbc306dbbe2ebb61d89cfd902be9e3e28c243ec0be1
  (pre-compile). Source maps extended (sections "Second form").
- 16:46 GATE 6 PASS, receipt **1795905914289270715-3511993** (log `gate-006.log`), first compile of all four:
  `…CommonTupleInstallTargetsV2` (e426d09e…, frozen hash stands), `…CommonTupleInstallProofV2` (02fd0fab…),
  `…CommonTupleRawFreeTargetsV2` (13882196…, frozen hash stands), `…CommonTupleRawFreeProofV2` (30e3edc6…), all rc 0.
  `exact_TypedContextPacket`, `exact_TypedContextInstallation`, `exact_RawFreeTuple` (V2 namespaces): axioms
  [propext, Classical.choice, Quot.sound]. Evidence `COMMON-TUPLE-V2-EVIDENCE.json`.
- 16:46 `COMMON-TUPLE-INTERFACE.md` v2: §1 now layers 0/1/2a with the V2 quantifier order; §5 marks what is checked on
  the tuple; §6 answers G's six requests (probes before raw: done; composite `ext` calibration: the one missing
  hypothesis for instantiating layer 2a at G's raw program).
