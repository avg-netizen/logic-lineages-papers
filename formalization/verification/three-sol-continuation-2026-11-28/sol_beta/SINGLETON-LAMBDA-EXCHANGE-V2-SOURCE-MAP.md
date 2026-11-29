# Literal lambda exchange

Frozen `Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeTargetsV2.lean` SHA-256 `d915f4ee4f9507f174fe0c09555e06e6869d1f3c3961459f5d361ba64b97276d`. V2 uses direct two-input Program composition, maintaining the frozen V1 branch semantics and graphs. V1's attempted four-input AST convenience constructors are retained for provenance.

- `LiteralLambdaExchangeEquation` and `LiteralLambdaExchangeReject` expose the original `NumberedWindowExchangeAlgorithm.parts` tag-two row and the original `NumberedWindowSyntaxAlgorithm` arity and syntax conditions. The body lookup is the original smaller pair row, using `NumberedWindowAtomicApplicationTableProof.childRow`.
- `LambdaExchangeFrontCalibrated` evaluates the exact same original exchange for every input at the two-input front, including mixed tags and malformed raw endpoints.
- `OpenLiteralLambdaExchange` extracts and builds the actual original typed syntax checks, equal binder, and immediate child raw exchange. It supplies a physical branch required by the fixed least observer, which additionally needs typed substitution preservation under both contexts.
