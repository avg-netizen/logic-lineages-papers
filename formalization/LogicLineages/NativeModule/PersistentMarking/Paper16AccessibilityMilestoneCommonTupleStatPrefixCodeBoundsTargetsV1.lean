module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBinderCellBoundsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1

/-! The actual dense physical binder prefix is bounded by the actual
wrapped raw term. No decoded external length or numeric evaluation. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPrefixCodeBoundsTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
def OpenStatPrefixCodeBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (binders leaf out : OTerm α),
    D B Γ (statLambdaWrapGraph out binders leaf) → D B Γ (ltF binders (suc out))
def OpenStatPrefixCapBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (binders leaf out cap : OTerm α),
    D B Γ (statLambdaWrapGraph out binders leaf) → D B Γ (ltF out (suc cap)) →
    D B Γ (ltF binders (suc cap))
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPrefixCodeBoundsTargetsV1
