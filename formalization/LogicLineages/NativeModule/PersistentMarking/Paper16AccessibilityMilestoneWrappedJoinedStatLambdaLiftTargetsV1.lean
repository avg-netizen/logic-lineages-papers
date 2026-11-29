module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedRawFunctionLiftProof

/-! A known original child edge lifts through its actual common lambda
binder and the actual parent Q windows on the same original source body. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaLiftTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)

def OpenStatLambdaWrappedRaw : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (s : Settings) (base : Program 2)
    (T V TV M cv i : Program 1) (leaf : Nat → Program 3) (other C W L : Program 3)
    (Hraw : Program 2) (Qc : ConstructorPrograms),
    let Q := joinedAuxiliaryWindow s base T V TV M
    let old := selectedJoinedRaw s base T V TV M leaf (lambdaFallback other)
    let wrapped := constructorExt S K C cv TV i W L Hraw Qc old
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty childCtx childTy binder a w b : OTerm α),
      D B Γ (programGraph wrapped (suc z) ![childCtx,childTy,a,w,b]) →
      D B Γ (windowAt Q ctx ty (rawLambdaTerm binder a)) →
      D B Γ (windowAt Q ctx ty (rawLambdaTerm binder b)) →
      D B Γ (programGraph wrapped (suc z)
        ![ctx,ty,rawLambdaTerm binder a,lambdaWitnessTerm w,rawLambdaTerm binder b])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaLiftTargetsV1
