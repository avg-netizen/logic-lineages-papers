# The re-selected reference window (`ShapeLiteralWindowRows`) — source map (Fable D, 28 November 2026)

**Serves.** Paper 16 `lem:arithmetic-accessibility`. One installed window per closed source universe on
which everything exported by `exact_FrontLiteralWindowRows` (Fable B3) and by
`exact_FrontLiteralWindowSubstitution` (Fable C) holds again, and on which two more leaf programs are
visible: the window leaf is `variableFrontWindow Tg (lambdaClipWindow base₀)` and the syntax leaf is
`variableFrontSyntax tv (selectedValidity V₀)`.

**How it was produced.** `regen_shape.py` (this directory), by text substitution from untouched sources:

| New module (`…Paper16AccessibilityMilestone…`) | Source | Source sha256 |
| --- | --- | --- |
| `ShapePacketV2` (`exact_ShapeLambdaJoinedMemoPacketAt`) | `FrontPacketV2` (Fable B2; itself generated from the coordinator's `NumberedWindowInternalLiteralLambdaJoinedMemoPacketProof`, whose sha256 at this generation is `4d9bbc3f0218b1fce0edb50744b6afc460907244e623fa00efd4649b6445d897`) | `d216dcf3…d18b6e` |
| `ShapeRulesV2` (`exact_ShapeLambdaJoinedRulesAt`) | `FrontRulesV2` | `a6ab141c…db6be1` |
| `ShapeWindowTargetsV2` (`ShapeLambdaWindow`, `ShapeLiteralWindowWithSeedLeast`) | `FrontWindowTargetsV2` | `d44be49d…990920` |
| `ShapeWindowProofV2` | `FrontWindowProofV2` | `b914f1d6…7bfff5` |
| `ShapeTypingTargetsV2` (`ShapeLiteralWindowTyping`), `ShapeRowsTargetsV2` (`ShapeLiteralWindowRows`) | statement text of Fable C's `FrontSubstitutionTargetsV2` | `0be86f94…663ca7` |

The substitutions: `variableFrontSyntax t V₀ ↦ variableFrontSyntax t (selectedValidity V₀)`,
`variableFrontWindow g base₀ ↦ variableFrontWindow g (lambdaClipWindow base₀)`; in the packet the two
calibration transfers gain one composition each (`exact_CoverSelectedValidityCalibration`,
`exact_LambdaClipWindowCalibrated`); names `Front… ↦ Shape…`; imports and opens for the two new programs.
Hand-written: `ShapeTypingProofV2` (the text of `FrontTypingProofV2` with K1 instantiated at the decorated
inner leaves) and `ShapeRowsProofV2`.

**`ShapeLiteralWindowRows` asserts**, beyond `FrontLiteralWindowSubstitution` word for word:
`HeaderedSyntaxLeaf V`, `NoGroundLambdaLeaf base`; for every `c`: `GroundNotLambda A c`,
`CarrierShapeCases A c Q` (D1), and `NeutralReducts → LambdaReducts → LambdaInstances → AllTerms`.

**Not claimed.** The three remaining rows; any field of `SubstitutionRows`; `TypedCarrierComputability`;
`AllTerms`. It is a new existential selection: nothing is asserted about the windows chosen inside
`exact_FrontLiteralWindowRows` or `exact_FrontLiteralWindowSubstitution`.

**Dependency caveat (inherited).** If `FrontPacketV2`, the coordinator's packet proof, or any of the
sources above changes, rerun `regen_shape.py` into fresh names and re-gate.
