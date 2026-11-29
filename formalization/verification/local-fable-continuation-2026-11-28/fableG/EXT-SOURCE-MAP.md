# EXT: the constructor extension of the common tuple's raw program and its contract

Frozen target module `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneConstructorStepExtTargetsV1.lean`
sha256 `1270ef30618cf00b0e9ba05da490f19e6e0393c0692e96002294c9f11ace1118` (first gate `1795905741292927412-3509127`, pass).

**Serves.** `constructorStep` and, through the request of `../fableF/COMMON-TUPLE-INTERFACE.md` §3, every row
of the common tuple that reads the raw program: `A.raw = ext rawOld`.

**Definition.** `constructorExt S K C cv tv i W₀ L H Q raw` =
`statRaw cv tv (compiledStat S K C i W₀ L (statChildPath i cv tv four L) permutation Q) four`,
`four = fourHeadRaw cv tv i L (guardedChildLeast W₀ L) K H Q raw`. No argument reads an installed window.
`exact_ExtIsFiveRootRaw`: at the window's own programs it is the `fiveRootRaw` of RAW-CASES (by `rfl`), so
`A.raw = constructorExt … (chosenH A.probes W) Q₀ rawOld` gives `ConstructorInstallation` through INSTALLATION.

**Contract (all for arbitrary inner `raw`, any body `B`, any context `Γ`, tape `![ctx,ty,q,w,r]`).**

| Theorem | Statement |
|---|---|
| `exact_ExtErase` | `ext raw` accepted ⇒ `raw` accepted |
| `exact_ExtIntroAwayFromRoots` | `raw` accepted, `rawRootAt` value `z` at (0,1), (1,0), (2,3), (3,0), (4,1) ⇒ `ext raw` accepted |
| `exact_ExtIntroNonRoot` | `raw` accepted, `rootTest` value `z` at `![q,w,r]` ⇒ `ext raw` accepted |
| `exact_ExtIntroOtherRoot` | `raw` accepted, root payload `frameSlot 0 1` = `rawCons (numeral tag) (packedBody fields)` with `4 < tag` ⇒ `ext raw` accepted |
| `neverRoot`, `otherRoot` (proof module, public) | the two rejection lemmas, for any (tag, arity) |

**Assumed.** Nothing. **Not claimed.** `ActualRawCalibration … raw → ActualRawCalibration … (ext raw)`: the three
wrapper calibrations are checked separately (`…InstalledCopyProofV1.exact_GuardedHeadRulesCalibration`,
`…SelectRawCalibrationProofV1`, `…StatRestrictedRawProofV1.exact_StatRestrictedRawCalibration`), their composition
on `constructorExt` is not stated or proved here. Nothing about introduction at a root with tag 0–4 (those are
the guarded constructor rules; their introduction needs the positive checks — `…GuardedForwardProofV1`).
