module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaContextTickProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardProofV1
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraph (programGraph)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback lambdaWitnessSmaller)
open NumberedWindowInternalSparseRawRunLiftOwnProof (ownRunLift)
open Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardTargetsV1
open Paper16AccessibilityMilestoneCommonTupleLambdaContextTickProofV1 (exact_OpenLambdaContextTick)

attribute [local irreducible] programGraph

theorem exact_OpenLambdaOwnForward : OpenLambdaOwnForward := by
  intro P other B α Γ binder a child b k accepted
  exact ownRunLift P (fullLambdaFallback other) k
    ![rawLambdaTerm binder a,lambdaWitnessTerm child,rawLambdaTerm binder b] ![a,child,b]
    (exact_OpenLambdaContextTick P other B α Γ _ binder a child b)
    (lambdaWitnessSmaller child) accepted

#print axioms exact_OpenLambdaOwnForward
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardProofV1
