# Lexical lambda front under the existing window wrappers

`lexicalResultBase` and its two goals are frozen in
`Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalTargetsV2.lean`,
SHA-256 `054ed950d0398d30d5d626cabac8f437376a1384a077e395a98f6251e750df72`.
V2 preserves V1's program and accounts for finite intrinsic result
support in its calibration premise. The original calibrated
`lambdaLexicalBase` is inserted inside the original bound/bottom type
front, lambda clip, bound front, variable front, and finite result
wrapper. Existing local proof interfaces for the outside fronts still
apply to that program expression.

The open proof removes the actual joined/strict/sealed layers, uses
the original non-auxiliary branch to obtain the selected intrinsic
row, and reads the lexical body's original pushed-context window
and its result type. The body report is in the earlier intrinsic
window named by `ActualPrecedingLambdaChild`. A same-Q bridge for
arbitrary recursive children is separate.
