module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

/-! The original sparse raw lambda encoding is monotone in the leaf
under the same physical binder list. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapOrderTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)

def OpenStatLambdaWrapWeak : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (binders a b q r : OTerm α),
    D B Γ (ltF a (suc b)) →
    D B Γ (statLambdaWrapGraph q binders a) →
    D B Γ (statLambdaWrapGraph r binders b) →
    D B Γ (ltF q (suc r))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapOrderTargetsV1
