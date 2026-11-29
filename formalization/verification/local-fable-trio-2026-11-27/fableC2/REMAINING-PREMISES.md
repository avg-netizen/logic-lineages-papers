# What `AllTerms` on the reference window rests on — current list (this file supersedes `fableC/REMAINING-PREMISES.md`)

Fable C2 (continuing Fable C's list). Kept current after every gated piece; history of changes at the end.
Module prefix: `LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestone…`
(below `P16…`). Receipts: `fableC2/LEDGER.md` (this lane) and `fableC/LEDGER.md` (before 01:12). Last update: 28 November 01:35 (UTC−6, `date`).

## The statement

For every closed `K` there is an installed window `A` (with its `L₀` and beta instance program
`U`) such that, for every `c`,

> `∀ (P : StackPrograms) (Q : ConstructorPrograms) (N : Nat) (bt : Program 3),`
> `OpenRows A L₀ U c P Q N bt → AllTerms A c`.

- **Gated on the reference window:** `P16…ShapeOpenRowsProofV2.exact_ShapeLiteralWindowOpenRows`
  (receipt `1795851187402800280-2326359`). The window is Fable D's
  `exact_ShapeLiteralWindowRows` (receipt `1795849187679720321-2302992`), unchanged; the
  statement is `ShapeLiteralWindowRows` word for word with three conjuncts added:
  `CarrierMatching A c`, `CarrierDownward A c` (theorems there) and the line above.
- **For any other window** (in particular after a re-selection by the programs lane):
  `P16…OpenRowsProofV2.exact_AllTermsFromOpenRows` (same receipt) — for an arbitrary installed
  window over a closed `K`: guard equation + joined rules (`JoinedAt`) + `GeneralSeedLeast A c`
  + the window's reduction `TypedCarrierComputability A c → AllTerms A c` + `OpenRows` ⟹
  `AllTerms A c`. All four hypotheses are conjuncts every reference window so far exports, so
  re-attaching the line is one `fun P Q N bt rows => exact_AllTermsFromOpenRows …`.
- Intermediate: `exact_SubstitutionRowsFromOpenRows` (`OpenRows` ⟹ Fable C's
  `SubstitutionRows`), then S1 (`exact_TypedComputabilityFromSubstitution`, receipt
  `1795845856362495947-2271089`).

So `lem:arithmetic-accessibility` on the window needs: **fourteen programs and a number**
(`StackPrograms` 7, `ConstructorPrograms` 6, `bt`; the rank bound `N`) and **the thirty fields
of `OpenRows A L₀ U c P Q N bt`** (`P16…OpenRowsTargetsV2`, sha256 `eca7ea09…4c9a`; field text
copied by script from the three structures below). The fields are: `boundRecognizer`
(`P.bound = boundSource`, a choice, not a row); rows 2–11, 13, 14 of the first table; rows
15a–15j (`step` is named `constructorStep` in `OpenRows`); rows 16a–16g. Rows 1, 12, 15, 16,
16h are no longer premises. Definitions of the three source structures:
`P16…SubstitutionInductionTargetsV2` (sha256 `5f6588a9…24c0`),
`P16…ConstructorInductionTargetsV2` (`86f3d126…8510`), `P16…LambdaInvariantTargetsV2`
(`9541f84a…5cb8`).

## The programs (`StackPrograms`) — none exists yet

(The other parameter programs: `ConstructorPrograms` in section "Constructor fact", `bt` in
section "Lambda fact".)

| Field | Graph | Meaning |
| --- | --- | --- |
| `depth : Program 2` | `depthAt P n q` = `programGraph depth 1 ![n, q]` | the address `q` has structural depth below `n` |
| `inst : Program 3` | `instantiated P e q r` = `programGraph inst 1 ![e, q, r]` | `r` is the instance of the address `q` by the stack `e` (acceptance graph: may check that the stack's recorded binder types fit the context of `q`) |
| `push : Program 4` | `pushed P σ u e s` = `programGraph push 1 ![⌜σ⌝, u, e, s]` | `s` = `e` with `u` pushed at binder type `σ` |
| `empty : Nat` | numeral | the empty stack |
| `bound : Program 1` | `atom P.bound q` | bound-variable address (tag 1); with `P.bound = atomSource 1 2` field 12 is a theorem |
| `head : Program 1` | `atom P.head q` | constructor address (tags 4, 5) |
| `argument : Program 2` | `argumentOf P x a` | `a` is the address of a base or extra argument of the constructor address `x` |

## The rows of the structural induction (`SubstitutionRows A L₀ U c P`; fields 2–11, 13, 14 are fields of `OpenRows`)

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
| 12 | `boundNeutral` | `atom P.bound x ⊢ atom neutralSource x` | N4 | **theorem** when `P.bound = atomSource 1 2`: `P16…BoundNeutralProofV2.exact_BoundNeutral` (Fable D, per root; receipt `1795849333874764155-2304989`); `OpenRows` has the field `boundRecognizer : P.bound = boundSource` instead |
| 13 | `boundStep` | `carrier x`, `atom P.bound x`, `direct x y ⊢ atom bottomSource y` | N4 `BoundStep` | open — raw-slot front (Fable D2) |
| 14 | `instHead` | the instance `r` of a typed constructor carrier of depth `n+1` is a typed constructor carrier, and each typed argument of `r` is the instance of a typed carrier of depth `n` | S1 shape law tags 4, 5; H3 `ArgumentAddresses` | open — programs `inst`, `argument`, `depth`; opaque `V₀`, `base₀` |
| 15 | `constructorFact` | typed constructor carrier with `argumentsOn A P x` is computable | **H3**, the induction (L) | **derived** from `ConstructorRows A c P Q N` (`exact_ConstructorFactFromRows`, gated) — section "Constructor fact" |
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

## Lambda fact (row 16) — decomposed, gated (16h closed)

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
| 16h | `downward` | `carrier w`, `typedAt τ w`, `C_τ(w)`, `edge w w'` ⊢ `C_τ(w')` | **N7** on carriers | **theorem** on every window with the joined rules and `GeneralSeedLeast` (`exact_CarrierDownwardFromSeedLeast`) — next section |

Already theorems and used inside: N2, N3, N6, B2, L1, L2. The printed "substituting a fresh
variable first gives `I(V)`" is internal: the induction is on `I(w)` for `w` the beta target of
`x` at a free variable, so the circularity of map row B5 does not arise.

## N7 (row 16h) — closed, gated

`P16…CarrierMatchingProofV2.exact_CarrierMatchingFromSeedLeast` (receipt
`1795850967777763201-2322573`; targets `P16…CarrierMatchingTargetsV2`, sha256 `cc0c70a9…ef66`):
joined rules + `GeneralSeedLeast A c` ⟹ `CarrierMatching A c` (`carrier f`, `edge f g`,
`accepts g u v` ⊢ `∃w (accepts f u w ∧ edge w v)`; round-6 M1 with the carrier premise Fable B3
found necessary). Same module: `exact_CarrierDownwardFromSeedLeast` ⟹ `CarrierDownward A c`
(with Fable C's `exact_CarrierDownwardFromMatching`, receipt `1795849324508887799-2304370`),
which is row 16h without its typing premise. The six suppliers of map row N7 compose as the map
said; the two pieces it listed as unwritten are in the proof module (`matchedRename`,
`edgeRewrite`). Both `CarrierMatching A c` and `CarrierDownward A c` are conjuncts of
`exact_ShapeLiteralWindowOpenRows`. The round-6 statement `ApplicationEdgeMatching` (no carrier
premise) stays unproved and is not needed.

## Constructor fact (row 15) — decomposed, gated

`P16…ConstructorInductionProofV2.exact_ConstructorFactFromRows` (receipt
`1795850584173914469-2317718`; syntax module `P16…ConstructorInductionSyntaxV2`, receipt
`1795850454775452311-2316245`): the frozen `ConstructorFactFromRows`
(`P16…ConstructorInductionTargetsV2`, sha256 `86f3d126…8510`, unchanged):
`ConstructorRows A c P Q N → ConstructorFact A c P`, and `ConstructorFact A c P` is row 15
verbatim. The four nested inductions of (L) are internal derivations (meta strong induction on
the head rank; slice induction on J of the base multiset; `natInduction` on the label bound and
the ω case; slice induction on J of the extras). So **row 15 is replaced by six programs, a
bound and ten rows**; no guard equation and no joined rules are needed.

Programs (`ConstructorPrograms`, none exists yet):

| Field | Graph | Meaning |
| --- | --- | --- |
| `rank : Program 1` | `rankIs Q r x` = `programGraph rank (numeral r) ![x]` | the head class of the constructor address `x` has rank `r` |
| `base : Program 1` | `baseOf Q x m` = `programGraph base m ![x]` | `m` is the code of the base argument multiset |
| `extras : Program 1` | `extrasOf Q x m` | `m` is the code of the extra argument multiset |
| `label : Program 2` | `labelBelow Q n x` = `programGraph label 1 ![n, x]` | the label of `x` is finite and below `n` |
| `omega : Program 1` | `atom Q.omega x` | the label of `x` is ω |
| `below : Program 2` | `lexBelow Q x' x` = `programGraph below 1 ![x', x]` | `x'` is below `x` in the order (L) |

and a meta-level bound `N : Nat` on the head ranks.

In every row `x` is a carrier with `atom P.head x`.

| # | Field of `ConstructorRows` | Says | Source | Status |
| --- | --- | --- | --- | --- |
| 15a | `rankTotal` | `x` has rank `r` for some `r < N` (meta disjunction) | finite induction on head classes | open — program `rank` |
| 15b | `baseTotal` | ∃ `m`: `baseOf x m` | — | open — program `base` |
| 15c | `extrasTotal` | ∃ `m`: `extrasOf x m` | — | open — program `extras` |
| 15d | `labelCases` | `atom Q.omega x`, or ∃ `n`: `labelBelow (n+1) x` | label in ℕ ∪ {ω} | open — programs `label`, `omega` |
| 15e | `labelZero` | `labelBelow 0 x ⊢ ⊥` (no premise on `x`) | — | open — program `label` |
| 15f | `baseAccessible` | `argumentsOn A P x`, `baseOf x m` ⊢ `J(m)` (`membership true m`) | J1 (`exact_FinishMultisets`) with N6 | open — needs the members of `m` to be arguments of `x` |
| 15g | `extrasAccessible` | `argumentsOn A P x`, `extrasOf x m` ⊢ `J(m)` | J1 with N6 | open — same |
| 15h | `belowFinite` | `x` of rank `r < N`, base `mb`, label below `n+1`, extras `me`; `x'` a constructor carrier with `lexBelow x' x` ⊢ one of: rank of `x'` is some `r' < r`; rank `r` and base `mb'` with `edge true mb mb'`; rank `r`, base `mb`, label below `n`; rank `r`, base `mb`, label below `n+1`, extras `me'` with `edge true me me'` | the order (L) | open — program `below` |
| 15i | `belowOmega` | the same with `atom Q.omega x`: third case "label of `x'` below some `n'`", fourth case "`x'` has label ω and smaller extras" | the order (L) | open — program `below` |
| 15j | `step` | typed constructor carrier `x` with computable arguments and `smallerOn A c P Q x` ⊢ `C_τ(x)`; `smallerOn x` = every constructor carrier with computable arguments that is `lexBelow x` is computable at each of its types | **H1** with the per-rule paragraph (N1, N7, B7, L1) | open — one row; splitting it into the eight rule cases needs the explicit rule programs |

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

6. (added 28 Nov 01:35) After a window re-selection: re-attach the open-rows line to the new
   window with `exact_AllTermsFromOpenRows S K _ A L₀ _ c closed guard rules general allTerms`
   (the five arguments are the binder `Closed K` and four conjuncts of the window statement;
   pattern: `P16…ShapeOpenRowsProofV2`), and `CarrierMatching` / `CarrierDownward` with
   `exact_CarrierMatchingFromSeedLeast` / `exact_CarrierDownwardFromSeedLeast … rules general`.
7. (added 28 Nov 01:35) `ConstructorPrograms` (rows 15a–15j): the six coordinate programs of
   the order (L). Only `rank`, `base`, `extras`, `label`, `omega` read one address; `below` is
   the comparison. Rows 15a–15e are totality/shape facts of the readers; 15h/15i say that
   `below` implies one of the four lexicographic cases (one direction only: `below` need not
   decide the order (L) exactly; it has to be contained in it, by 15h/15i, and to contain
   every pair `(x', x)` at which the proof of row 15j `step` calls its hypothesis
   `smallerOn`). 15f/15g need J1
   (`exact_FinishMultisets`: `MembersAccessibility` at a member program) plus "every member of
   the base / extra multiset code of `x` is an argument of `x`" — not written here because the
   member program of J1 is not exported by the reference window.

If a field cannot be made derivable in the stated form, freeze the corrected statement under a
new name and note it here. `OpenRows` copies the field text, so a changed field means: a new
structure (re-run `fableC2/regen_open_rows.py` after pointing it at the corrected source
structure — it refuses to overwrite, so give the outputs a new name) and a re-gate of the two
short assembly proofs (`P16…OpenRowsProofV2`, `P16…ShapeOpenRowsProofV2`); the induction
proofs (`…SubstitutionInductionProofV2`, `…ConstructorInductionProofV2`,
`…LambdaInvariantProofV2`) only change if the field they consume changes.

## History

- 28 Nov 00:05 — first version, after gates 4 and 5 (S1 and the front statement).
- 28 Nov 00:58 — after gate 7: row 16 (`lambdaReducts`) replaced by `bt` and rows 16a–16h
  (`LambdaInvariantRows`).
- 28 Nov 01:02 — after gate 8: row 16h (`downward`) replaced by `CarrierMatching A c`.
- 28 Nov 01:10 — root's notice: field 1 and field 12 are theorems (root / Fable D); reference
  window is `exact_ShapeLiteralWindowRows`; gate 9 froze the constructor-induction reduction
  (proof not written); section "Assigned to the programs lane" added.
- 28 Nov 01:23 — Fable C2 takes over the list (this file supersedes `fableC/REMAINING-PREMISES.md`).
  After gates C2-1 and C2-2: row 15 (`constructorFact`) replaced by `ConstructorPrograms`, `N`
  and rows 15a–15j (`ConstructorRows`); `exact_ConstructorFactFromRows` is a theorem.
- 28 Nov 01:34 — after gates C2-3/C2-4: row 16h is a theorem (`CarrierMatching`, `CarrierDownward`
  from the joined rules and `GeneralSeedLeast`). After gate C2-5: the remaining list is the flat
  structure `OpenRows` (30 fields; rows 1, 12, 15, 16, 16h discharged inside
  `exact_SubstitutionRowsFromOpenRows`); the statement on the reference window is
  `exact_ShapeLiteralWindowOpenRows`; "The statement" section rewritten accordingly.
  (Clock note: the times of the two C2 history entries were first written as estimates, 01:42 and
  02:16; corrected here to the receipts' file times.)
