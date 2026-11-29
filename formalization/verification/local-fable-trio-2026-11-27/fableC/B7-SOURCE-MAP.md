# B7 — the lambda fact with an object instance premise — source map

Fable C, 28 November 2026. Serves `lem:arithmetic-accessibility` (`ordinals.tex` 127–140: "The
lambda fact is also needed. … The neutral argument gives the application and hence the
lambda."); map row B7 (with B5, B6, B8, N7, N6, L2) of `../fableB3/TYPED-COMPUTABILITY-MAP.md`;
target: the frozen open row `LambdaReducts` of `P16…TypedRowsTargetsV2`, which is field 16 of
`SubstitutionRows`.

Modules (`LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestone…`):
`LambdaInvariantTargetsV2` (frozen), `LambdaInvariantSyntaxV2`, `LambdaInvariantProofV2`.

## Printed step → internal step

| Printed | Internal |
| --- | --- |
| "Suppose every computable instance `V[x:=U]` is computable." | `instancesFormula p bt σ τ x` = `∀ u w (C_σ(u) ∧ betaTarget bt x u w → C_τ(w))`; interderivable with the meta-level `InstancesComputable` of `…TypedRowsTargetsV2` (`instancesMeta`, `instancesObject`; rows `outcomeTarget`, `targetOutcome`) |
| "Substituting a fresh variable first gives `I(V)`." | `variableTarget` gives `u` free, `w` with `betaTarget x u w`; `C_τ(w)` by the instance premise and N3; `I(w)` by `targetTyped` and N6 |
| "Induct on this accessibility while retaining the universal instance premise." | `actualInternalSliceInduction` at `psi w` := `∀ x u` (typed non-neutral carrier `x`, free-variable carrier `u`, `betaTarget x u w`, `instancesFormula x` → `C_{σ→τ}(x)`); premise shape `psiShape` |
| "The direct reducts of `(λx.V)U` are its given beta instance, a function-side body reduct, or bottom." | B2 `exact_WindowBetaApplication` (uses B1 `betaCases`) inside `lambdaFromReducts` |
| "For a body reduct, substitution takes a raw step to a raw path or equality" | `lambdaStep` (class of the reduct), `instanceStep` (path or equality, any argument), `variableInstanceStep` (path, at a variable) |
| "Downward closure and the induction hypothesis therefore make every reduct computable." | `instancesStep` (instance premise of the reduct: `downward` or equality transport), then the induction hypothesis `descend` at the moved instance |
| "The neutral argument gives the application and hence the lambda." | N1 inside B2; arrow introduction L1 |

## Assumed / not claimed

Every field of `LambdaInvariantRows` is a hypothesis; the program `bt` is a parameter and is
not written. Not claimed: that a `bt` with these rows exists on any window. The statement is
for all source types `σ τ` (as `LambdaReducts` is), not only those of `K`.

`lambdaStep` asks only for the *class* of a direct reduct of a non-neutral typed carrier
(bottom, or again typed non-neutral): the relation between the bodies (the map's
`LambdaStepInversion` conclusion) is not needed as a separate statement, because the proof
uses the body step only through the beta targets, i.e. through `instanceStep` and
`variableInstanceStep`.
