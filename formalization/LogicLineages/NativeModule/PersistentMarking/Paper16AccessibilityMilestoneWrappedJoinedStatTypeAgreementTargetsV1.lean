module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeWrapTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadTargetsV1

/-! An actual Mark/Lower terminal atom and the same physical lambda
prefix force the two independently read annotations to agree. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeAgreementTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)

def OpenStatTerminalTypeAgreement : Prop :=
  ∀ (F Decl : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binders q r a b leftTy rightTy : OTerm α),
    D B Γ (statTerminalPair Decl a b) →
    D B Γ (statLambdaWrapGraph q binders a) → D B Γ (statLambdaWrapGraph r binders b) →
    D B Γ (unary (annType F Decl) leftTy q) → D B Γ (unary (annType F Decl) rightTy r) →
    D B Γ (eqn leftTy rightTy)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeAgreementTargetsV1
