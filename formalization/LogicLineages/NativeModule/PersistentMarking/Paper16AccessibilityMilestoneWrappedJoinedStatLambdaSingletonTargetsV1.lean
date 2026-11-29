module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaLiftTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLabelStepTargetsV1

/-! Emit the exact original singleton path after lifting one actual
wrapped child reduction through the physical common lambda binder. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaSingletonTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1 (fourHeadRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneWrappedJoinedStatLabelStepTargetsV1 (StatStepEndpoints)

def OpenStatLambdaSingleton : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (s : Settings) (base : Program 2)
    (T V TV M cv i : Program 1) (leaf : Nat → Program 3) (other C W L : Program 3)
    (Hraw : Program 2) (Qc : ConstructorPrograms),
    let Q := joinedAuxiliaryWindow s base T V TV M
    let old := selectedJoinedRaw s base T V TV M leaf (lambdaFallback other)
    let wrapped := constructorExt S K C cv TV i W L Hraw Qc old
    let middle := fourHeadRaw cv TV i L (guardedChildLeast W L) K Hraw Qc old
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty childCtx childTy binder a w b x y : OTerm α),
      let q := rawLambdaTerm binder a
      let r := rawLambdaTerm binder b
      let cert := lambdaWitnessTerm w
      D B Γ (unary cv (suc z) ctx) → D B Γ (unary TV (suc z) ty) →
      StatStepEndpoints Q L i B Γ ctx ty q r x y →
      D B Γ (programGraph wrapped (suc z) ![childCtx,childTy,a,w,b]) →
      D B Γ (programGraph (statChildPath i cv TV middle L) (suc z)
        ![addressTerm ctx ty x,singletonCertificate y q cert r,addressTerm ctx ty y])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaSingletonTargetsV1
