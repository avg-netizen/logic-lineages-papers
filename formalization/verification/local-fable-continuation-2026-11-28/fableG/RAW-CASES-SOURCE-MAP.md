# RAW-CASES: `constructorStep` reduced to the cases of one raw step

Frozen target module `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneConstructorStepRawCasesTargetsV1.lean`
sha256 `85f3564d72e676bc0730a876cb1602111b721307c83466e0906a44ce8929514d` (frozen after its first passing gate, receipt `1795905155054405763-3500063`).

**Serves.** Field `constructorStep` of `OpenRows` (`…OpenRowsTargetsV2`), i.e. the constructor
induction step of `lem:arithmetic-accessibility` (`ordinals.tex`, "The neutral lemma reduces this assertion
to its direct reducts … These exhaust the rules").

**Statements.**

| Name | Kind | Content |
|---|---|---|
| `TypedDirectEdgeOpen` | closed, every installed window with `CarrierTypingCases` | a direct edge out of an address typed at τ opens to one raw tape with literal addresses, the tape's type code, guards, raw acceptance, both least reports, and a target that is a carrier typed at τ |
| `ConstructorReductCasesFromRawCases` | implication, every installed window | `ConstructorReductCases A c P Q` from `RawDispatch`, `FiveRootsCase`, `AbstractionRootCase`, `BottomRootCase`, `ContextualCase` |
| `FiveRootsCaseOnInstalledRaw` | closed given `ConstructorInstallation` | the checked five-root consumer in this vocabulary |
| `ConstructorStepOnInstalledRaw` | implication | the field body (`ConstructorStep A c P Q`) from `JoinedAt`, `CarrierShapeCases`, `Closed K`, `CarrierTypingCases`, `CarrierDownward`, `ConstructorInstallation` and the four open premises |

**Assumed (named, not proved here).** `RawDispatch` (rule exhaustion on the tuple's raw program),
`AbstractionRootCase` (root rule 5), `BottomRootCase`, `ContextualCase` (argument reductions).
`ConstructorInstallation A P Q C W₀ oldRaw extrasFuel` is the list of program equations of
`FiveConstructorRootReducts`; `oldRaw` is arbitrary.

**Not claimed.** Any of the four open premises; existence of a window with the installation equations;
the field on any window; anything about `instHead`. The assembly is an internal conditional statement and
is not one of the seven fields.

**Why each open premise is a faithful case of the paper's list.** Root tags follow
`NumberedWindowInternalLiteralRootDispatchNumericProof.shapes`: (0,1) Mark, (1,0) Lower, (2,3) Select,
(3,0) Copy, (4,1) Stat — the five of `FiveRootReport`; (5,0) abstraction creation; the remaining root
outcome of `ConstructorRootCases` is the bottom-shaped target; a successful non-root tick
(`rootTest` value `z`, cf. `OpenContextualWitnessNotRoot`) is a base/extra argument reduction.
