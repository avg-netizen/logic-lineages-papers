module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1

/-! A replayed body certificate lifts to the two genuine observed parent
matrix images, at the exact next binder depth and original own-run machine. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaMatrixReplayTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalSparseRawRun (ownRun)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)

def OpenLambdaMatrixOwnReplay : Prop :=
  ∀ (M P other : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth binder a b left right childLeft childRight cert k : OTerm α),
    D B Γ (programGraph (singletonMatrixValue M) (suc childLeft) ![arg,suc depth,a]) →
    D B Γ (programGraph (singletonMatrixValue M) (suc childRight) ![arg,suc depth,b]) →
    D B Γ (programGraph (singletonMatrixValue M) (suc left) ![arg,depth,rawLambdaTerm binder a]) →
    D B Γ (programGraph (singletonMatrixValue M) (suc right) ![arg,depth,rawLambdaTerm binder b]) →
    D B Γ (programGraph (ownRun P (fullLambdaFallback other)) (suc k) ![childLeft,cert,childRight]) →
    D B Γ (programGraph (ownRun P (fullLambdaFallback other)) (suc k) ![left,lambdaWitnessTerm cert,right])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaMatrixReplayTargetsV1
