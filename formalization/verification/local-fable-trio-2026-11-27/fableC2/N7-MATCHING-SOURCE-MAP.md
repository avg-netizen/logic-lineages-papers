# N7 — backward application matching on carriers — source map

Fable C2, 28 November 2026. Serves `lem:arithmetic-accessibility` (`ordinals.tex`, proof:
"computability is preserved by ⇝ and R_S … Function-side closure gives downward closure of
(T)"); map row N7 of `fableB3/TYPED-COMPUTABILITY-MAP.md`; row 16h of `REMAINING-PREMISES.md`.

Targets module: `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneCarrierMatchingTargetsV2.lean`
(definitions only; sha256 in `LEDGER.md`).

- `CarrierMatchingFromSeedLeast`: `JoinedAt A L₀ U c → GeneralSeedLeast A c → CarrierMatching A c`.
- `CarrierDownwardFromSeedLeast`: `JoinedAt A L₀ U c → GeneralSeedLeast A c → CarrierDownward A c`.

`CarrierMatching`, `CarrierDownward` are the frozen definitions of
`…CarrierDownwardTargetsV2` (Fable C), unchanged.

Assumed: the joined rules at the window's own programs (`JoinedAt`; only `forward` is used) and
K2 for arbitrary carriers (`GeneralSeedLeast A c`, frozen by Fable B3). Both are conjuncts of
the reference window statement `ShapeLiteralWindowRows`.

Not claimed: `ApplicationEdgeMatching` (the round-6 statement without the carrier premise),
`GeneralSeedLeast` on windows that do not export it, any other row.

Derivation (composition of accepted laws, no new arithmetic): open the path
(`exact_OpenLiteralPositiveCertificateRows`: both ends report one context and type); open the
acceptance at the later function (`exact_OpenLiteralApplicationRows`); the context and type of
the later function read twice agree (`valueUnique`) and are moved to the earlier function
(`outputTransport`); `GeneralSeedLeast` + `exact_OpenLiteralApplicationFromReportedLeast` give
an accepted application of the earlier function; `forward` sends it along the path;
`exact_UniqueGuardedApplication` identifies the image with the given result; the path's target
is rewritten along the equation (equality elimination with `edgeSubst`).
