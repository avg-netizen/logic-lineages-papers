# Explicit rule and substitution programs — scope (Fable D, 28 November 2026)

Written before any rule program, as the brief requires. Purpose: for the leaf programs that rows H1
(constructor step exhaustion), B8 (substitution/step commutation), N4 (bound variables) and B6 (lambda
step inversion) wait on, say which function each realizes, whether a visible program already exists,
what writing one costs, and which accepted theorems take the program as a calibrated parameter.

**What was read.** Definitions read in their files this session: `NumberedWindowRootDispatchAlgorithm`
(`Rules`, `fixed`, `parts`), `NumberedWindowMarkRootAlgorithm`, `…BinderRootAlgorithm`,
`…SelectAlgorithm`, `…StatRootAlgorithm`, the head of `…CopyAlgorithm`, `NumberedWindowRawContextAlgorithm`
(`next`, `tick`, `raw`), `…InternalLiteralRootDispatchNumericProof.LeafFit`,
`…InternalLiteralBetaLeafProof` (`literalBetaLeaf`, `withBetaLeaf`, `InstanceFit`),
`…InternalLiteralAuxRootLeafDefinitions.leafAtAuxiliary`, `…InternalSparseRawTickTargets`
(`ActualFallback`), `…InternalLiteralAtomicRawGuardProof` (`guardedRaw`, `freeTest`, `bottomTest`,
`exactRawBottom`), the definitions `singletonBound`, `singletonLambda`, `singletonAtoms`,
`shiftHitLiterals`, `shiftHitBound`, `zeroDepthInstance`, `DepthInstanceFit`, `ShiftHitFit`, and the
packet proof `…FrontPacketV2`. **Not read:** the proofs of the numeric calibrations, the bodies of
`NumberedWindowSingletonAlgorithm.output`, `NumberedWindowShiftAlgorithm.output`,
`NumberedWindowOwnerAlgorithm`, `NumberedWindowStatAlgorithm.replacement`, `context` of the raw context
algorithm, and `singletonAtomicDispatch`. Sizes below are estimates from the definitions, not from a draft.

PM = `LogicLineages/PersistentMarking/`.

## 1. The root rule checkers `leaves tag : Program 3` (tape `[source, certificate, target]`)

**Function realized.** One predicate for all tags:
`LeafFit rules leaf := ∀ tag q cert r fs, unpackNode cert = some (tag, fs) →
evaluate (leaf tag) [q, cert, r] = (parts rules q r tag fs).toNat` with
`rules = NumberedWindowRootDispatchAlgorithm.fixed entries heads`. Every rule has the form
`guarded src dst v = syntaxBits src ∧ syntaxBits dst ∧ v`.

| tag | rule | function (`PM/NumberedWindow…`) | content `v` | needs, besides field reads |
| --- | --- | --- | --- | --- |
| 0 | mark | `MarkRootAlgorithm.mark k` | source tag 4 `[f, base]`; target `= packNode 5 [f, (declaration f).1, k, base, 0]` | the head declaration table `declaration` |
| 1 | lower | `MarkRootAlgorithm.lower` | source tag 5 `[f, ty, k+1, base, extras]`; target `= packNode 5 [f, ty, k, base, extras]` | nothing: field reads, predecessor, one packing |
| 2 | select | `SelectAlgorithm.select extra i domains` | source tag 5, label ≠ 0; the chosen argument `q` has annotation `(plan result domains).1` and `applyCopies … q route = target` | `annotations`, `OwnerAlgorithm.plan`, `applyCopies` (list recursion over the route) |
| 3 | copy | `CopyAlgorithm.copy entries heads` | source tag 5 and target tag 4 related by `copyRows` (`allowedTarget`, `copies`, `declaration`) | the signature tables `entries`, `heads`; `copies` |
| 4 | stat | `StatRootAlgorithm.stat entries heads part` | source tag 5, target tag 4, `allowedTarget`, and `StatAlgorithm.replacement base part base'` (multiset replacement by a partition certificate) | `readPartition`, `replacement` (the Dershowitz–Manna step; the largest) |
| 5 | fabs | `BinderRootAlgorithm.fabs` | source tag 5 at an arrow result; target `= packNode 2 [dom, packNode 5 [f, cod, k, shift base, shift extras ++ [bound 0]]]` | `ShiftAlgorithm.output 1 0` (shift under the new binder) |
| 6 | beta | `BinderRootAlgorithm.beta` | **already explicit**: `literalBetaLeaf Va U` installed by `withBetaLeaf` | — |
| 7 | bottom | `MarkRootAlgorithm.bottom` | `target = packNode 3 [(annotations src).1]`, `src ≠ target` | the annotation `(annotations src).1` (course-of-values table; field 0 only for tags 0, 1, 3) |

**Does a visible program exist?** No explicit Gorbow program for tags 0–5, 7 was found. What exists:

* existence from primitive recursiveness only: `PM/NumberedWindowMarkRootProgram{Targets,Proof}`
  (`SimpleRootPrograms := UnaryLabelProgram ∧ BinaryProgram lower ∧ BinaryProgram bottom`, each `∃ p`),
  and likewise `…BinderRootProgram…`, `…StatRootProgram…`; the installed `leaves` come from
  `exact_ConcretePairedCoveredTypedAuxTuple` with `orig.fit : LeafFit …`;
* the visible wrapper `leafAtAuxiliary`: on an **auxiliary (tag 6) source** tags 0–5 already reject
  visibly, tag 6 adds `functionLambdaHeader`, tag 7 adds `targetBottom`. (So "no root rule 0–5 applies to
  an application" is derivable today; the map did not list this.)
* the atomic raw guard `guardedRaw`: free (tag 0) and bottom (tag 3) **sources** are decided before the
  inner checker (`exactRawBottom`).

**Which theorems take the leaf as a calibrated parameter** (so that re-instantiation is restatement):
`exact_LiteralBetaLeafFit xs heads V U vFit uFit leaf fit : LeafFit (fixed xs heads) (withBetaLeaf V U leaf)`
(the template: replace one tag, keep `LeafFit`), `exact_AuxiliaryLeafFit`, `exact_LiteralRootNumeric`,
then the packet (`…FrontPacketV2` / `…ShapePacketV2`, lines "leafFit", "rootFit", "sideA", "sideW",
"rawFit"), which uses nothing about `leaves` except `LeafFit`. The open consumer
`PM/NWILDirectRuleCasesProof.exact_OpenLiteralDirectRuleCases` exposes `bit (leaf tag) ![source, payload,
target]` for an arbitrary `leaf`. So an explicit leaf for one tag needs: (i) the program; (ii)
`LeafFit` preserved by `withXLeaf` (numeric, one tag); (iii) the open inversion law of the program;
(iv) the packet regenerated with `leaves := withXLeaf … (leafAtAuxiliary oldLeaf)` — with
`regen_shape.py` this is one more text substitution and one gate.

**Size, smallest first.** lower (tag 1): two syntax calls (the installed `Va` is calibrated,
`ActualRawSyntax Va`), `header 5 5` on the source, five field comparisons, one predecessor — about the
size of `literalBetaLeaf` (which needed ≈190 lines of numeric proof and ≈150 of open proof). bottom
(tag 7): the same plus an explicit annotation program (none found; `emitRawBottom` reads field 0 and is
right only for tags 0, 1, 3). mark (tag 0): plus `declaration`. fabs (tag 5): plus an explicit shift on
two argument lists. select, copy: owner routes and signature tables. stat: the multiset replacement —
by far the largest (the J-side `permutation` observer is the nearest existing explicit multiset code).

**Recommendation.** Proof of concept = **lower (tag 1)**: explicit `lowerLeaf Va`, `withLowerLeaf`,
`LeafFit` preserved, and the open law "`bit (lowerLeaf Va) ![q, w, r]` ⟹ `q = (5; f, ty, suc k, b, e)` and
`r = (5; f, ty, k, b, e)`". It exercises every step of the pipeline (program, one-tag `LeafFit`, open
inversion, packet regeneration) with no new arithmetic. **Not implemented in this session** (see ledger).

## 2. The contextual checker `other : Program 3`

**Function realized.** `ActualFallback p := ∀ q w r, evaluate p [q, w, r] = encodeFrame (fallbackValue q w r)`,
`fallbackValue q w r = (unpackNode w).bind (fun (tag, fields) => next tag fields q r)`,
`next` = one frame of `NumberedWindowRawContextAlgorithm.context` (descend into one child of source and
target with the rest equal). **Visible already:** the lambda frame (`lambdaFallback other =
branch lambdaWitnessTest (otherLambdaCases other) chosenLambdaFrame`). **Opaque:** argument frames of
heads (tags 4, 5) and the function side of an application. Existence only (`exact_ConcreteFallback`).
**Parameter of:** `exact_LiteralLambdaFallback`, `exact_DescendingFallback` (packet lines "otherFit",
"FFit"). An explicit frame program per witness tag is field reads and equality tests (list-position
descent for head arguments needs an explicit "replace the i-th element" check). Smaller than select/copy,
larger than lower. Needed by H1 (argument steps) and B6.

## 3. The substitution leaves `seed : Program 3`, `H : Program 2`

**Functions realized.** `DepthInstanceFit seed : evaluate seed [a, d, q] = depthInstanceValue a d q =
((NumberedWindowSingletonAlgorithm.output a d q).1.map succ).getD 0` (substitute `a` for index `d` in
`q`); `ShiftHitFit H : evaluate H [a, d] = ((NumberedWindowShiftAlgorithm.output d 0 a).1).getD 0 + 1`
(shift `a` by `d`). Both are course-of-values recursions on the raw code.

**Visible already** (correcting the map's caveat on B8/S1): the installed instance program is
`U = zeroDepthInstance (singletonLambda Va shift (singletonBound Va shift seed))` with
`shift = shiftHitLiterals Va H`. `singletonBound V H U = singletonAtoms V (branch (singletonSyntax V) 0
(singletonBoundDispatch H U))`: atoms (by the name and docstring of `singletonAtoms`: free and bottom
rows) and the bound row are physical; `singletonLambda` adds the lambda row (one unfolding, child call
at the bumped depth goes to the fallback). `shiftHitLiterals`: "bound literals are raised, free and
bottom literals are retained, and the supplied `H` is reached only by invalid codes and the remaining
tags (2, 4, 5, 6)". So `seed` is reached on tags **4, 5, 6** (and below a lambda), `H` on tags
**2, 4, 5, 6**.

**Parameter of:** the packet takes `mk : Program 1 → Program 2` with `mkFit : ActualRawSyntax Vs →
InstanceFit (mk Vs)` — the instance program is *already a parameter of the packet*; the rules module
supplies `exact_SingletonLambdaLiteralsInstanceConstructor`, `exact_ShiftHitLiteralsFit`. Re-instantiation
at more visible rows is restatement.

**Size.** A row for tag 6 (application: substitute in both children, re-pack) and rows for tags 4, 5
(map substitution over one or two argument lists) in the style of `singletonLambdaDispatch` — each is
"one unfolding with the child calls going to the fallback", which gives the *shape law* S1 needs
(instance of a node is the node of the fallback's values) but **not** the recursion: the children's
instances are still `seed`'s values. Fable C's `SubstitutionRows` asks for `inst` as an acceptance
graph of its own (`StackPrograms.inst`), so the cheaper route for S1 may be an `inst` program that
*checks* a claimed instance row by row (acceptance, not computation) and whose calibration against
`U` is needed only at the beta rule (`instLambda`). That is a design decision for the S1 owner.

## 4. Raw guard fronts (N4, B6) — front tests suffice here

* **N4 `boundStep`** (field 13 of `SubstitutionRows`): extend the raw guard by a tag-1 source test,
  `boundGuardedRaw raw := branch (atRawSource (header 1 2)) raw (conjunction raw exactRawBottom)`
  (`exactRawBottom` already emits `packNode 3 [field 0]`, and field 0 is the annotation of a bound
  variable). Missing statements, in order:
  1. numeric: `step xs s Γ requested (packNode 1 [t, i]) witness y = true → y = bottomRaw t` — the tag-1
     analogue of `NumberedWindowAtomicRawStepTargets.ExactConcreteAtomicRawStep` (its two proof modules,
     `…AtomicRawStepRootProof` 85 lines and `…ContextProof` 67 lines, are the template: every root rule
     requires source tag 4, 5 or 6 except bottom, and no context frame descends into a leaf);
  2. calibration of the wrapper (analogue of `exact_LiteralAtomicGuardedRaw`, 170-line module);
  3. open laws (analogue of `…AtomicRawGuardOpenProof`, 113 lines), including pass-through of the
     existing free/bottom guard laws;
  4. the raw slot of the packet is `guardedRaw raw` through `exact_ReinstallLiteralAtomicRawPacket`, and
     `guardedRaw` is named in 75 modules: a second wrapper needs that reinstall lemma restated and the
     joined-rules proofs re-run with the wrapper threaded (not a pure text substitution: the rules
     modules open `guardedRaw` by `exact_OpenLiteralAtomicRawUnderlying`).
  The recognizer side is done: `exact_BoundNeutral` (field 12) at `boundSource = atomSource 1 2`.
* **B6 lambda step inversion**: the coordinator's
  `PM/NWILLambdaScopedAddressedProof.exact_OpenAddressedScopedLambdaCases` already gives "root certificate
  or typed body reduction at the pushed context" for a lambda source, but on the *prefix-certified* raw
  program `prefixRaw Q (selectedJoinedRaw …)`, not on the installed
  `guardedRaw (strictDualRaw …)`. Installing it is a raw-slot re-selection of the same kind as item 4.
  Excluding root rules 0–5, 7 at a lambda source then needs either the rule leaves' source-tag tests
  (a front on `leaves`: "tags 0–5 reject unless the source header is 4 or 5", numerically true by the
  table above — a front test, not a rule program) or the explicit rules of §1.

## 5. Order I would take

1. N4 raw front (items 1–4 of §4) together with the lambda-source front on `leaves` — both are front
   tests, both change the raw slot, so one re-selection.
2. lower (tag 1) as the first explicit rule, then bottom (needs the annotation program), mark, fabs.
3. `other`'s argument frames.
4. select, copy, stat last; stat only together with the J-side multiset rows.
