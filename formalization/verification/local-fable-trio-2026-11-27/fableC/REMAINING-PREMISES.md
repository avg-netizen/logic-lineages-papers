# What `AllTerms` on the reference window rests on — current list

Fable C. Kept current after every gated piece; history of changes at the end.
Module prefix: `LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestone…`
(below `P16…`). Receipts: `LEDGER.md`. Last update: 28 November 01:10 (UTC−6).

## The statement

For every closed `K` there is an installed window `A` (with its `L₀` and beta instance program
`U`) such that, for every `c`,

> `∀ P : StackPrograms, SubstitutionRows A L₀ U c P → AllTerms A c`.

- Reference window (per root, 28 Nov): Fable D's `P16…ShapeRowsProofV2.exact_ShapeLiteralWindowRows`
  (receipt `1795849187679720321-2302992`), which carries this conjunct together with
  `GroundNotLambda` and `CarrierShapeCases` as theorems.
- Same conjunct on the earlier front window: this lane's
  `P16…FrontSubstitutionProofV2.exact_FrontLiteralWindowSubstitution` (receipt
  `1795845923504551736-2271924`).
- Both rest on `P16…SubstitutionInductionProofV2.exact_TypedComputabilityFromSubstitution`
  (receipt `1795845856362495947-2271089`): guard equation + joined rules + `SubstitutionRows`
  ⟹ `TypedCarrierComputability`; and on S1 itself, `exact_SubstitutionInductionFromRows`.

So `lem:arithmetic-accessibility` on the window needs: **seven programs** (`StackPrograms`) and
**the sixteen fields of `SubstitutionRows A L₀ U c P`**; three of the sixteen are discharged or
reduced below. Definitions: `P16…SubstitutionInductionTargetsV2` (sha256 `5f6588a9…24c0`).

## The programs (`StackPrograms`) — none exists yet

| Field | Graph | Meaning |
| --- | --- | --- |
| `depth : Program 2` | `depthAt P n q` = `programGraph depth 1 ![n, q]` | the address `q` has structural depth below `n` |
| `inst : Program 3` | `instantiated P e q r` = `programGraph inst 1 ![e, q, r]` | `r` is the instance of the address `q` by the stack `e` (acceptance graph: may check that the stack's recorded binder types fit the context of `q`) |
| `push : Program 4` | `pushed P σ u e s` = `programGraph push 1 ![⌜σ⌝, u, e, s]` | `s` = `e` with `u` pushed at binder type `σ` |
| `empty : Nat` | numeral | the empty stack |
| `bound : Program 1` | `atom P.bound q` | bound-variable address (tag 1); with `P.bound = atomSource 1 2` field 12 is a theorem |
| `head : Program 1` | `atom P.head q` | constructor address (tags 4, 5) |
| `argument : Program 2` | `argumentOf P x a` | `a` is the address of a base or extra argument of the constructor address `x` |

## The rows (`SubstitutionRows A L₀ U c P`)

| # | Field | Says | Map row | Status |
| --- | --- | --- | --- | --- |
| 1 | `arrowClosed` | `σ→ρ ∈ K ⟹ σ ∈ K ∧ ρ ∈ K` | — | **theorem** on closed `K`: `P16…ArrowClosedProofV2.exact_ArrowClosedOfClosed` (root; receipt `1795849663095740328-2308734`) |
| 2 | `depthZero` | `depthAt P 0 q ⊢ ⊥` | S1 (c) | open — program `depth` |
| 3 | `depthTotal` | `carrier q ⊢ ∃n depthAt P (n+1) q` | S1 (c) | open — program `depth` |
| 4 | `shape` | a typed carrier of depth `n+1` is: free variable / bottom / bound variable / constructor / (at an arrow type only) non-neutral / accepted application `x u` with `x : σ→τ`, `u : σ` typed carriers of depth `n` | D1, D2 (tag 6), D3; contains `GroundNotLambda` | open — to be assembled from Fable D's `CarrierShapeCases`, `GroundNotLambda` (theorems on the reference window) plus D3 (application decoding), the depth of the two parts, and the recognizers (`freeSource`/`bottomSource` also test the stored type: D2's `storedTypeFits`) |
| 5 | `instFree` | instance of a free variable is a free-variable carrier | S1 shape law tag 0 | open — program `inst` |
| 6 | `instBottom` | instance of a bottom is a bottom carrier | S1 shape law tag 3 | open — program `inst` |
| 7 | `instApplication` | `accepts x u q`, `instantiated e q r` ⊢ `∃ rx ru`: `instantiated e x rx`, `instantiated e u ru`, `accepts rx ru r` | S1 shape law tag 6 (D4) | open — program `inst` + class coherence of the application guard (map D3 (ii)) |
| 8 | `instLambda` | the instance `r` of a typed non-neutral carrier `q` of depth `n+1` is a typed non-neutral carrier; every aligned beta outcome `y` of `r` at `u` (data of `BetaOutcomeAt`) is `instantiated s b y` for a typed carrier `b` of depth `n` with `pushed σ u e s` | substitution lemma `(λ.V)[e] U ⇝ V[U::e]`; D2 (lambda body) | open — programs `inst`, `push`, `depth`; opaque `base₀`, `seed`/`H` |
| 9 | `pushBound` | under a pushed stack a bound variable goes to the pushed argument (only at the pushed type) or to the old stack's image of a bound variable of the same type | template `boundFirst`/`boundLater` | open — programs `inst`, `push` |
| 10 | `instEmpty` | `carrier q ⊢ instantiated P empty q q` | template `emptySubstitute` | open — program `inst` |
| 11 | `emptyBound` | the empty stack sends bound variables to bound-variable carriers | template `identityEnvironment` | open — program `inst` |
| 12 | `boundNeutral` | `atom P.bound x ⊢ atom neutralSource x` | N4 | **theorem** when `P.bound = atomSource 1 2`: `P16…BoundNeutralProofV2.exact_BoundNeutral` (Fable D, per root; receipt `1795849333874764155-2304989`) |
| 13 | `boundStep` | `carrier x`, `atom P.bound x`, `direct x y ⊢ atom bottomSource y` | N4 `BoundStep` | open — raw-slot front (Fable D2) |
| 14 | `instHead` | the instance `r` of a typed constructor carrier of depth `n+1` is a typed constructor carrier, and each typed argument of `r` is the instance of a typed carrier of depth `n` | S1 shape law tags 4, 5; H3 `ArgumentAddresses` | open — programs `inst`, `argument`, `depth`; opaque `V₀`, `base₀` |
| 15 | `constructorFact` | typed constructor carrier with `argumentsOn A P x` is computable | **H3**, the induction (L) | **statement of the reduction frozen, proof not written** — section "Constructor fact" |
| 16 | `lambdaReducts` | `LambdaReducts A L₀ U c` (frozen in `P16…TypedRowsTargetsV2`) | **B7** function-side half | **derived** from rows 16a–16h (`exact_LambdaReductsFromRows`) — section "Lambda fact" |

Proved from these (no longer premises): N4 `exact_BoundVariablesComputable` (from 12, 13), S1,
`TypedCarrierComputability`. `GroundNotLambda`, `NeutralReducts`, `LambdaInstances` are not
needed as separate premises.

Two further named premises, used **only** to recover the older rows and not needed for
`AllTerms`:

| Name | Says | Used by |
| --- | --- | --- |
| `DirectPreservesType A c` | one raw hop preserves the type of a typed carrier | `exact_NeutralReductsFromSubstitution` |
| `BetaTargetTyped A L₀ U c` | the aligned beta outcome of a typed non-neutral carrier is a typed carrier at the codomain (map B3) | `exact_LambdaInstancesFromSubstitution` |

## Lambda fact (row 16) — decomposed, gated

`P16…LambdaInvariantProofV2.exact_LambdaReductsFromRows` (receipt
`1795849173935560846-2302524`): guard equation + joined rules (both exported by the window) +
`LambdaInvariantRows A L₀ U c bt` ⟹ `LambdaReducts A L₀ U c`. So **row 16 is replaced by one
program and eight rows**, all in `P16…LambdaInvariantTargetsV2` (sha256 `9541f84a…5cb8`).
Same module: `exact_ObjectLambdaFactFromRows` (the lambda fact with the instance premise as the
object formula `instancesFormula`).

Program: `bt : Program 3`, graph `betaTarget bt x u w` = `programGraph bt 1 ![x, u, w]` — "`w`
is the address of the beta instance of the lambda address `x` at the argument address `u`". Not
written. The map (B7) notes the relation is expressible with visible programs
(`programGraph U`, `programGraph A.least`, `addressReport`); rows 16a/16b say that `bt`
computes it.

In every row `x` is a carrier typed at `σ → τ` (any source types) with `(atom neutralSource x).not`.

| # | Field of `LambdaInvariantRows` | Says | Map row | Status |
| --- | --- | --- | --- | --- |
| 16a | `outcomeTarget` | `accepts x u t`, `direct t y` ⊢ `BetaOutcomeAt … x u y (betaTarget bt x u y)` | B1/B3 bridge | open — (a) once `bt` is written |
| 16b | `targetOutcome` | `betaTarget bt x u w` ⊢ ∃ `t` and the 17 terms of an aligned beta row: `accepts x u t`, `direct t w`, `unary`, `unary`, `parsedApplicationInputs`, `AlignedBetaRow … w` | bridge | open — (a); needs K2 at the application seed (`GeneralSeedLeast`, gated) and the beta leaf |
| 16c | `targetTyped` | `betaTarget bt x u w` ⊢ `carrier w` ∧ `typedAt τ w` | B3 | open — (a): `BetaAddressProof` consumers + `exact_ApplicationResultTyped` |
| 16d | `variableTarget` | ∃ `u w`: `carrier u`, `atom freeSource u`, `betaTarget bt x u w` | B5 (existence half) | open — fresh probe (K1) + beta step |
| 16e | `lambdaStep` | `direct x y` ⊢ `atom bottomSource y` ∨ (`typedAt (σ→τ) y` ∧ `(atom neutralSource y).not`) | **B6** (class part only) | open — raw-slot front (Fable D2) |
| 16f | `variableInstanceStep` | `direct x y`, `y` non-neutral, `u` a free-variable carrier, `betaTarget x u w` ⊢ ∃ `w'`: `betaTarget y u w'` ∧ `edge w w'` | **B8** at a variable | open — opaque `seed`, `H`, `leaves` |
| 16g | `instanceStep` | `direct x y`, `y` non-neutral, `betaTarget y u w'` ⊢ ∃ `w`: `betaTarget x u w` ∧ (`w' = w` ∨ `edge w w'`) | **B8** (round-6 M6) | open — opaque `seed`, `H`, `leaves` |
| 16h | `downward` | `carrier w`, `typedAt τ w`, `C_τ(w)`, `edge w w'` ⊢ `C_τ(w')` | **N7** on carriers | **reduced** to `CarrierMatching A c` — next section |

Already theorems and used inside: N2, N3, N6, B2, L1, L2. The printed "substituting a fresh
variable first gives `I(V)`" is internal: the induction is on `I(w)` for `w` the beta target of
`x` at a free variable, so the circularity of map row B5 does not arise.

## N7 (row 16h) — reduced, gated

`P16…CarrierDownwardProofV2.exact_CarrierDownwardFromMatching` (receipt
`1795849324508887799-2304370`): joined rules + `CarrierMatching A c` ⟹ `CarrierDownward A c`
(`carrier f`, `C_τ(f)`, `edge f g` ⊢ `C_τ(g)` at every source type; no typing premise), which
gives row 16h verbatim. **Row 16h is replaced by `CarrierMatching A c`**
(`P16…CarrierDownwardTargetsV2`, sha256 `63e2bd5d…`, full hash in the ledger): `carrier f`,
`edge f g`, `accepts g u v` ⊢ `∃w (accepts f u w ∧ edge w v)` — round-6 M1 with the carrier
premise Fable B3 found necessary. `CarrierMatching` itself is **not proved** (not attempted:
suppliers and unwritten pieces are in map row N7; of the two unwritten pieces, the equality
transport in the second argument of `edge` is immediate from `edgeSubst` in the way
`…SubstitutionInductionSyntaxV2.computableRewrite` is from the substitution law of `formula`).

## Constructor fact (row 15) — reduction frozen, proof not written

`P16…ConstructorInductionTargetsV2` (receipt `1795849718984752525-2309461`, definitions only):
`ConstructorFactFromRows : ConstructorRows A c P Q N → ConstructorFact A c P`, where
`ConstructorFact A c P` is row 15 verbatim. **Not proved**; plan in `H2-SOURCE-MAP.md`. Until it
is, row 15 stands as one premise. If the plan is carried out, row 15 becomes: six programs
(`ConstructorPrograms`: `rank`, `base`, `extras`, `label`, `omega`, `below`), a bound `N`, and
the rows `rankTotal`, `baseTotal`, `extrasTotal`, `labelCases`, `labelZero`, `baseAccessible`,
`extrasAccessible`, `belowFinite`, `belowOmega`, `step` (H1 with the per-rule arguments).

## Assigned to the programs lane (Fable D2) — requests, in order of leverage

1. `P.bound := atomSource 1 2` (so field 12 is `exact_BoundNeutral`) and field 13 `boundStep`
   exactly as stated (the raw-slot front for tag 1).
2. Row 16e `lambdaStep` exactly as stated: only the *class* of a direct reduct of a typed
   non-neutral carrier is asked (bottom, or typed at the same arrow type and non-neutral); the
   body step is not needed in this row.
3. Field 4 `shape` from `CarrierShapeCases` + `GroundNotLambda`: the six classes are stated
   with `atom freeSource`, `atom bottomSource`, `atom P.bound`, `atom P.head`,
   `(atom neutralSource q).not` and an accepted application; the application case needs D3
   with **both parts at depth `n`**, so the choice of `depth` belongs with it. Two readings of
   `depthAt P n q` satisfy fields 2–3 by construction: "the raw code (third field of the
   address) is below `n`" or "the syntax checker accepts with fuel `n`".
4. `bt` (rows 16a–16d): the beta-target program over the visible `U`, `A.least`,
   `addressReport`.
5. `inst`, `push`, `empty` (fields 5–11, 14 and the pushed-stack part of 8): a simultaneous
   substitution program with recorded binder types. If `inst` is built by iterating the
   installed `U`, fields 5, 6 at tags 0, 3 hit the opaque `seed`/`H`; an explicit substitution
   on every tag avoids that.

If a field cannot be made derivable in the stated form, freeze the corrected statement under a
new name and note it here; the induction modules take the rows as a structure, so a changed
field means a changed structure and a re-run of the (short) proofs.

## History

- 28 Nov 00:05 — first version, after gates 4 and 5 (S1 and the front statement).
- 28 Nov 00:58 — after gate 7: row 16 (`lambdaReducts`) replaced by `bt` and rows 16a–16h
  (`LambdaInvariantRows`).
- 28 Nov 01:02 — after gate 8: row 16h (`downward`) replaced by `CarrierMatching A c`.
- 28 Nov 01:10 — root's notice: field 1 and field 12 are theorems (root / Fable D); reference
  window is `exact_ShapeLiteralWindowRows`; gate 9 froze the constructor-induction reduction
  (proof not written); section "Assigned to the programs lane" added.
