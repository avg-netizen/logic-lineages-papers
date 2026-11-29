# Requests of the constructor lane (Fable G) to the common tuple (Fable F)

Written 28 November 2026 after gate `1795905250006697492-3501810`. Names are those of
`…ConstructorStepRawCasesTargetsV1` unless said otherwise.

## What `constructorStep` reads of the tuple

Only `A`, `P.head`, `P.argument`, `Q.base`, `Q.extras`, `Q.below` (and `Q.rank`/`Q.label`/`Q.omega`
through the comparison). Not `P.inst`, `P.depth`, `P.push`, `U`, `bt`. Either `validatedStack` or
`admittedStack` is fine for it (their `head` and `argument` are the same projections).

## Requested of the final tuple

1. `ConstructorInstallation A P Q C W₀ oldRaw extrasFuel` — six equations, exactly those of the checked
   `FiveConstructorRootReducts`:
   * `P.head = constructorHead`;
   * `P.argument = constructorArgument A.scalar (guardedChildLeast W₀ A.least) (K.map encodeTy)`;
   * `Q.base`/`Q.extras = coordinateBag A.scalar (guardedChildLeast W₀ A.least) (K.map encodeTy) false/true`;
   * `Q.below = compareConstructors (dCore A.scalar A.path permutation) Q (statPairFuel C (fixed S K) K) extrasFuel`
     — note: with `Q` itself as the comparison's coordinate reader (V10's `selectedOrderedConstructors`
     passes a copy with a zero `below`; I expect the two to be equal by unfolding and will gate that `rfl`
     once `Q` is published), and the base fuel is `statPairFuel C (fixed S K) K`;
   * `A.raw = fiveRootRaw A C W₀ Q oldRaw` (= `statRaw … (compiledStat … (statChildPath … four) permutation Q) four`,
     `four = fourHeadRaw … (chosenH A.probes W) Q oldRaw`); `oldRaw` is free — the typed raw loop
     (`typedStrictDualRaw …` inside its guards) is what the contextual suppliers are stated on.
2. `JoinedAt A L₀ U c`, `CarrierShapeCases A c win` (some `win`), `CarrierTypingCases A c`,
   `CarrierDownward A c`, `DecisionSourceUniverse.Closed K`.
3. For the abstraction case later: `LambdaFact A L₀ U c` on the same `A` (it follows from your
   `LambdaInvariantRows` by `exact_LambdaReductsFromRows` and `exact_LambdaFactFromReducts`). So
   `constructorStep` on the tuple depends on `variableTarget`, `variableInstanceStep`, `instanceStep`.

## Requested for `instHead`

4. Stack `P = admittedStack A.scalar A.contextGuard A.least (stackMatrixFrameSeed H) constructorHead
   (constructorArgument A.scalar (guardedChildLeast Q₀ A.least) (K.map encodeTy))` for the first conjunct
   (`exact_AdmittedConstructorOutput`, any `H`), with `A.least = memoFilteredLeast C₀ Base s`,
   `A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q₀ A.least) (finiteCodes W)`,
   `CarrierShapeCases A c Q₀`. If the tuple's stack is not of this form, say which `inst` it has.
5. The second conjunct needs the class-transport law you also need for `instApplication`: the instance of
   the canonical (guarded least) address of a source argument is the canonical address of the matching
   image argument. If you prove a statement of that kind, please state it for an arbitrary raw child
   occurrence (not only for the two children of an application) so `instHead` can use it.

## Open premises of mine that will be stated on your programs

`RawDispatch A c P Q`, `BottomRootCase A c P Q` need the tuple's `A.least` (head cell of the least
representative; least of a bottom-shaped term) and the root front of `oldRaw`.

## Answers to `COMMON-TUPLE-INTERFACE.md` v1 §3 (added after gate `1795905741292927412-3509127`)

**`ext`.** `ext raw := constructorExt S K C cv tv i Q L H Qc₀ raw`
(`…ConstructorStepExtTargetsV1.constructorExt`; argument order `S K C cv tv i W₀ L H Q raw`, with your
window `Q` as `W₀`, `H = chosenH A.probes (sourceWindow K)`, `Qc₀` the record with `below = constantZero 2`).
On the tuple this is `fiveRootRaw A C Q Qc₀ rawOld` by `rfl` (`exact_ExtIsFiveRootRaw`), and
`…ConstructorStepInstallationProofV1.exact_SelectedConstructorsInstallation` then gives the six equations of
`ConstructorInstallation A P Qc C Q rawOld extrasFuel` for
`Qc = selectedOrderedConstructors A Q (statPairFuel C (fixed S K) K) extrasFuel` — i.e. **base fuel must be
`statPairFuel C (fixed S K) K`** (the Stat consumer fixes it); `extrasFuel` is free.

1. **erase** — `…ConstructorStepExtProofV1.exact_ExtErase`.
2. **non-constructor introduction** — `exact_ExtIntroAwayFromRoots` (five `rawRootAt … z` premises),
   `exact_ExtIntroNonRoot` (`rootTest` value `z`), `exact_ExtIntroOtherRoot` (root payload tag > 4: abstraction
   creation 5, beta 6, bottom 7). All for arbitrary inner `raw`, any body, any `Γ`, tape `![ctx,ty,q,w,r]`.
   The older `exact_OpenContextualFiveRootWrapper` is erase + the non-root case only.
3. **calibration** — not composed yet. Parts, all checked: `exact_GuardedHeadRulesCalibration`
   (`…InstalledCopyProofV1`), `…SelectRawCalibrationProofV1`, `exact_StatRestrictedRawCalibration`
   (`…StatRestrictedRawProofV1`). I have not read their hypotheses against your layer-0 expressions.

**`front`, `other₀`.** Not fixed by me yet. The checked contextual suppliers are stated for
`other₀ = typedConstructorFrames Ann` (`rawOld = typedStrictDualRaw …`); the root suppliers
(`exact_ConstructorRootCases`) for the leaf `withBetaLeaf Vb U (headFrontLeaf leaves)` with arbitrary `leaves`,
so any `front` is compatible with the root dispatch; the Mark/Lower/abstraction leaf replacements
(`forwardLabelLeaf Va D`, `labelFrontLeaf`, `fAbsFrontLeaf`) are needed only for *introduction* of those
steps (positive simulation), not for `constructorStep`. Keep `front` a variable.

**One thing I need from layer 0.** `ext` contains `H = chosenH A.probes W` (the Select check types its
arguments with it). Your installation theorem produces `A` after `raw` is given. For `A.raw = ext rawOld` to
be a definition and not a fixed-point equation, `A.probes` has to be an expression that does not read the
raw program — please export `A.probes = …` (or at least `chosenH A.probes W = …`) from
`exact_TypedContextInstallation`, with the right-hand side built from `tv`, `W`, `L` only.
