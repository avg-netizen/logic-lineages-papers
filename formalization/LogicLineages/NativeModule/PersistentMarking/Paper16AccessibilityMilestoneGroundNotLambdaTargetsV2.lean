module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypedRowsTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneGeneralSeedLeastTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2

/-! Frozen target: the row `GroundNotLambda` of
`Paper16AccessibilityMilestoneTypedRowsTargetsV2` as a derivation over visible code
(`lem:arithmetic-accessibility`; row "GroundNotLambda" of
`verification/local-fable-trio-2026-11-27/fableB3/TYPED-COMPUTABILITY-MAP.md` §3.1; Fable D,
27 November 2026; source map
`verification/local-fable-trio-2026-11-27/fableD/GROUND-NOT-LAMBDA-SOURCE-MAP.md`).

`GroundNotLambdaOnJoinedWindow`: on every installed window whose scalar is the finite filter
over the address scalar of a joined auxiliary window, if the strict window leaf `base` never
reports the ground code on a lambda-tagged key (`NoGroundLambdaLeaf base`, a property of the
program), then no scalar carrier typed at the ground type fails the neutral test.

The leaf hypothesis is discharged by `OpenLambdaClipWindow` and
`VariableFrontKeepsNoGroundLambda` for a leaf of the form
`variableFrontWindow Tg (lambdaClipWindow base₀)`, with `base₀` arbitrary.

Not claimed: that the window of
`Paper16AccessibilityMilestoneFrontRowsTargetsV2.FrontLiteralWindowRows` satisfies the leaf
hypothesis (its leaf is `variableFrontWindow Tg base₀` with an opaque `base₀`; the row needs a
window re-selected at the clipped leaf); the other three rows; `TypedCarrierComputability`. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneGroundNotLambdaTargetsV2

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (GroundNotLambda)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (NoGroundLambdaLeaf)

/-- `GroundNotLambda` from the installed scalar code and the leaf law. -/
def GroundNotLambdaOnJoinedWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (base : Program 2) (Tg V baseM : Program 1),
    A.scalar = finiteScalar
      (addressScalar A.contextGuard A.typeGuard
        (joinedAuxiliaryWindow s base Tg V A.typeGuard baseM) A.least)
      (finiteCodes W) →
    NoGroundLambdaLeaf base →
    ∀ c : Nat, GroundNotLambda A c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneGroundNotLambdaTargetsV2
