# `GroundNotLambda` — source map (Fable D, 27–28 November 2026)

**Serves.** Paper 16 `lem:arithmetic-accessibility` (`sections/ordinals.tex`, lemma near line 79), the
row `GroundNotLambda` of `…TypedRowsTargetsV2` (one of the four rows from which
`exact_FrontLiteralWindowRows` derives `AllTerms`; map row "GroundNotLambda" in
`../fableB3/TYPED-COMPUTABILITY-MAP.md` §3.1). Printed content: a term of ground type that is not neutral
would be a lambda abstraction, and a lambda abstraction has arrow type. In the paper this is a remark
about typed terms; in the installed window it is a statement about the strict window program at a row
whose head cell is the lambda tag, and that program's leaf was an existence witness.

**Choice made (brief, step 1: "decide which").** A front test on the window leaf, not the observed lambda
callback. Reasons: (i) the neutral recognizer `neutralSource` rejects on the head cell of the least
representative alone (`rawHeader = cellHead ∘ rawLeast` compared with 2); a failed test therefore gives
the *tag* and no arity, while both the observed callback and the legacy `lambdaLexicalBase` enter their
visible branch only under the full header `header 2 2` (tag and two fields); getting the arity needs the
syntax leaf's shape front (row D1) and the covered half of the window. (ii) The clip is self-contained:
no type program, no grammar hypothesis, one numeric fact. The observed callback / `lambdaLexicalBase` is
what D2 (child addresses) needs and is not replaced by this.

**Frozen statements.**

| Module (`LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestone…`) | Statement | Kind |
| --- | --- | --- |
| `LambdaClipWindowTargetsV2` | `lambdaTag`, `reportsOne`, `clipOne`, `lambdaClipWindow` | programs |
| | `LambdaClipWindowCalibrated` | numeric: `IntrinsicWindowCalibrated` preserved |
| | `NoGroundLambdaLeaf base` | open law as a property of a leaf program |
| | `OpenLambdaClipWindow` | the clipped leaf has it, arbitrary inner leaf |
| | `VariableFrontKeepsNoGroundLambda` | it passes through `variableFrontWindow T ·` |
| `GroundNotLambdaTargetsV2` | `GroundNotLambdaOnJoinedWindow` | the row, from the scalar equation and the leaf law |

**Assumed** by `GroundNotLambdaOnJoinedWindow`: the installed scalar is
`finiteScalar (addressScalar cv tv (joinedAuxiliaryWindow s base Tg V tv baseM) least) (finiteCodes W)`
(exported by every window selection of this round) and `NoGroundLambdaLeaf base`. Nothing about the
least program, the raw checker, the syntax leaf or the measure leaf.

**Not claimed.** The row on the window of `exact_FrontLiteralWindowRows` (its window leaf is
`variableFrontWindow Tg base₀` with an opaque `base₀`): that needs the packet re-selected at
`variableFrontWindow Tg (lambdaClipWindow base₀)`. Nothing about lambda nodes at arrow types.

**Numeric fact used.** If the head cell of `raw` is 2 then `intrinsicWindow s ctx raw ≠ 1`: either `raw`
is not a node (syntax bit false, value 0) or it is a node of tag 2 whose annotation is
`arrow dom _ = pair dom _ + 1 ≠ 0`, so the value is 0 or `≥ 2`
(`NumberedWindowAnnotationAlgorithm.termParts`, case 2).

**Supplier modules (no targets).** `…VisibleFrontSupportV2` (`byCases`, `addOne`,
`nonzeroBranchElim`, `tagAccept`, `tagReject`, `headerReject`) and `…CarrierWindowSupportV2`
(`inputsTransport`, `carrierWindowCases`, `joinedWindowHalves`, `baseValueAtNonAuxWindow`,
`lambdaHeaderOfNotNeutral`).
