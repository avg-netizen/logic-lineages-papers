# S1 — structural induction under computable substitution — source map

Fable C, 27–28 November 2026. Serves `lem:arithmetic-accessibility`
(`16-persistent-marking-termination-ordering/sections/ordinals.tex`, lines 79–186), last
paragraph of the proof: "Structural induction under a computable substitution now makes every
auxiliary term computable and hence accessible." Map row S1 of
`../fableB3/TYPED-COMPUTABILITY-MAP.md`; TARGETS.md checkpoint: `TypedCarrierComputability` on
the installed window.

Modules (all under `LogicLineages/NativeModule/PersistentMarking/`, prefix
`Paper16AccessibilityMilestone`):

| Module | Content |
| --- | --- |
| `SubstitutionInductionTargetsV2` | frozen definitions and statements |
| `SubstitutionInductionSyntaxV2` | substitution/renaming laws, the invariant `claim`, block instantiation |
| `SubstitutionInductionProofV2` | the derivations |
| `FrontSubstitutionTargetsV2`, `FrontSubstitutionProofV2` | the statement attached to the front window |

## 1. Representation of "a stack of computable arguments"

**External template** (read in full: `PM/NumberedWindowStructuralComputabilityTargets`,
`…StructuralEnvironmentProof`, `…StructuralLambdaProof`, `…StructuralComputabilityProof`):

- `StructuralComputableSubstitution`: `InWindow S K C τ q → Environment S K Γ hk C values →
  TypedComputable … τ (substitute values 0 q)`;
- `Environment … C values := ∀ i τ, C i = some τ → τ ∈ K →
  TypedComputable … τ (substitute values 0 (.bound τ i))` — a stack is *not* asked to be a list
  of computable terms; it is asked to send every bound position to a computable term;
- `extend`: `Environment C values → TypedComputable σ a → Environment (C.push σ) (.cons a values)`
  (by `boundFirst`, `boundLater`);
- `lambda`: the instance of a lambda is a lambda whose beta instance at `arg` is
  `substitute (.cons arg values) 0 body` (`NumberedWindowBindingPushProof.push`), computable by
  the hypothesis for the body at the extended environment;
- `everyTerm`: the statement at `.nil` (`identityEnvironment`).

**Internal form** (frozen):

| External | Internal (`…SubstitutionInductionTargetsV2`) |
| --- | --- |
| `values : NArgs` | a term `e` (a code); never inspected |
| `substitute values 0 q = r` | `instantiated P e q r` = `programGraph P.inst (suc z) ![e, q, r]` |
| `.cons a values` under `C.push σ` | `pushed P σ u e s` = `programGraph P.push (suc z) ![⌜σ⌝, u, e, s]` |
| `.nil` | the numeral `P.empty` |
| `Environment` | `environment data c p h P types e` = ⋀_{σ ∈ types} ∀ b w (`carrier b` ∧ `atom P.bound b` ∧ `typedAt h σ b` ∧ `instantiated P e b w` → `formula p σ w`) |
| `extend` | `pushedEnvironment` (proved from the row `pushBound`) |
| `identityEnvironment` | `emptyEnvironment` (proved from `emptyBound` and N4) |

Why this and not a coded list with an entry relation: the printed proof and the template use
the stack only through (i) the image of a bound variable, (ii) one push, (iii) the empty stack.
Stating exactly those three uses leaves the implementation free (simultaneous substitution
program, or iterated `programGraph U` at increasing depth — map row S1 (a)), and needs no
sequence coding in the invariant. `instantiated` is an *acceptance* graph (output `1`), so a
program that checks that the stack's recorded binder types fit the address's context is
allowed; this is what makes the context-free `environment` formula (it quantifies over all
bound-variable addresses, not only those of one context) a true statement about a pushed stack:
the row `pushBound` says the newest position is hit only at the pushed type.

`environment` contains the computability formulas `formula p σ w`, i.e. the inductive predicate:
it is an object formula of the language of ID₁ (a finite conjunction over the window's types of
`allBlock`s), not a program graph. The quantifier over stacks inside the invariant is a
first-order quantifier over the code `e`.

## 2. The induction principle

Not slice induction: carriers are not known to be in `I`. Not induction on the instance:
instances are not smaller. The statement is proved by **`natInduction` on a depth bound for the
uninstantiated address**, with invariant (`…SyntaxV2.claim`)

> `claim n` := ⋀_{τ ∈ K} ∀ q e r (`depthAt P n q` ∧ `carrier q` ∧ `typedAt τ q` ∧
> `environment e` ∧ `instantiated P e q r` → `C_τ(r)`).

`depthAt P n q` = `programGraph P.depth (suc z) ![n, q]`. Plain natural induction suffices (no
course-of-values form is needed, which the map noted is absent): the rows say that nothing has
depth `0` (`depthZero`), that the children of a compound address of depth `n + 1` have depth
`n` (`shape`, `instLambda`, `instHead`), and that every carrier has some positive depth
(`depthTotal`). Either reading the map proposed fits: "raw code of the least representative
below `n`" (children of a least representative are numerically smaller) or "the syntax checker
accepts with fuel `n`".

## 3. What is proved (receipts in `LEDGER.md`)

- `exact_BoundVariablesComputable` — N4 from `boundNeutral`, `boundStep` (neutral lemma N1,
  bottoms N2, `Arithmetic.directCarrier`).
- **`exact_SubstitutionInductionFromRows`** — S1: `JoinedAt A L₀ U c → SubstitutionRows A L₀ U c P →
  SubstitutionInduction A c P`.
- `exact_TypedComputabilityFromSubstitution` — guard equation, `JoinedAt`, rows ⟹
  `TypedCarrierComputability A c` (S1 at the empty stack).
- `exact_NeutralReductsFromSubstitution` — rows + `DirectPreservesType A c` ⟹ `NeutralReducts A c`.
- `exact_LambdaInstancesFromSubstitution` — rows + `BetaTargetTyped A L₀ U c` ⟹
  `LambdaInstances A L₀ U c`.
- `exact_FrontLiteralWindowSubstitution` — on the window of `exact_FrontLiteralWindowRows`:
  `∀ P, SubstitutionRows A L₀ U c P → AllTerms A c`.

Case by case, the successor step uses: free variables `instFree` + N3; bottoms `instBottom` +
N2; bound variables the environment condition alone; applications `instApplication` + the
hypothesis at both parts + arrow elimination (L1, map row D4); lambdas `instLambda` + the
lambda fact (`exact_LambdaFactFromReducts` at the field `lambdaReducts`) with the instance
premise supplied by the hypothesis at the body and the pushed stack; constructors `instHead` +
the hypothesis at every argument + `constructorFact` (H3).

## 4. Assumed / not claimed

- Every field of `SubstitutionRows` is a hypothesis. None is proved. The stack programs
  (`StackPrograms`: `depth`, `inst`, `push`, `empty`, `bound`, `head`, `argument`) are
  parameters; none is written (explicit programs are Fable D's lane).
- It is **not** claimed that programs satisfying the rows exist. The rows were written to be
  true of an honest implementation (reasoning in `REMAINING-PREMISES.md`, per row), but that
  has not been checked against any program, numerically or otherwise.
- `GroundNotLambda` is not used: the field `shape` offers the lambda class only at an arrow
  type, which contains it. `LambdaReducts` (B7's function-side half) is a field.
- `DirectPreservesType` and `BetaTargetTyped` are used only for the two corollaries that
  recover the rows of `…TypedRowsTargetsV2`; `TypedCarrierComputability` and `AllTerms` do not
  need them.
- The equivalence quotient: all rows are statements about addresses (least representatives).
  "All statements respect the finite equivalence quotient" is inside the rows.
