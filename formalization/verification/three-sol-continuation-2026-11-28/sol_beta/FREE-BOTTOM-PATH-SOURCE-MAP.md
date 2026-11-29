# Positive step from a typed free variable to bottom

The target `FreeBottomPositive` in
`Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomPathTargetsV1.lean`
is frozen at `c143752e440be565b75d8c559741e768d2f4e1a825cad359a4864666e7ee0193`.

The target carries the actual selected raw checker, its original joined
typed endpoint windows, the installed least reports at those endpoints,
and their original address reports. The physical raw witness comes from
`FreeBottomOwnProofV2.exact_FreeBottomOwnRun`. The original typed raw
checker is rebuilt by `exact_OpenRebuildLambdaChildRaw`. The original
raw-with-target checker, singleton fold and positive-edge introduction
are `exact_OpenRawWithTargetIntro`, `exact_OpenSingletonCore`, and
`exact_OpenLiteralPositiveFromFold`. The last theorem concludes the
genuine positive edge of the installed presentation.
