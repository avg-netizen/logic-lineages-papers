module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAuxiliaryMatrixReplayTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaChildRawRebuildProof

/-! Rebuild the exact typed raw checker on two independently observed
lambda images, using their actual original windows and replayed child. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAuxiliaryMatrixTypedTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm lambdaFallback)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm functionWitnessTerm)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseRawRun (ownRun)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)

def OpenAuxiliaryMatrixTypedRaw : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV baseM : Program 1)
    (leaf : Nat → Program 3) (other M : Program 3),
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    let P := atomicRoot (root (leafAtAuxiliary leaf))
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty arg depth dom cod a b operand left right childLeft childRight argImage cert : OTerm α),
      D B Γ (programGraph (singletonMatrixValue M) (suc childLeft) ![arg,depth,a]) →
      D B Γ (programGraph (singletonMatrixValue M) (suc childRight) ![arg,depth,b]) →
      D B Γ (programGraph (singletonMatrixValue M) (suc argImage) ![arg,depth,operand]) →
      D B Γ (programGraph (singletonMatrixValue M) (suc left) ![arg,depth,auxiliaryTerm dom cod a operand]) →
      D B Γ (programGraph (singletonMatrixValue M) (suc right) ![arg,depth,auxiliaryTerm dom cod b operand]) →
      D B Γ (windowAt Q ctx ty left) → D B Γ (windowAt Q ctx ty right) →
      D B Γ (bit (ownRun P (fullLambdaFallback other)) ![childLeft,cert,childRight]) →
      D B Γ (programGraph (selectedJoinedRaw s base T V TV baseM leaf (lambdaFallback other))
        (suc z) ![ctx,ty,left,functionWitnessTerm cert,right])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAuxiliaryMatrixTypedTargetsV1
