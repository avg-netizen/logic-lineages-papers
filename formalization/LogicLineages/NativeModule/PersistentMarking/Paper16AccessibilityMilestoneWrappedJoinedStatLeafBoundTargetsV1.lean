module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

/-! The original raw leaf and its physical stamp remain below the
wrapped source code and the same actual Stat cap. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLeafBoundTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)

def OpenStatWrappedLeafBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (binders leaf out : OTerm α),
    D B Γ (statLambdaWrapGraph out binders leaf) → D B Γ (ltF leaf (suc out))

def OpenStatStampCapBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binders head stored stamp bs es out cap : OTerm α),
    D B Γ (statLambdaWrapGraph out binders (labelOutput head stored stamp bs es)) →
    D B Γ (ltF out cap) → D B Γ (ltF stamp cap)

def OpenStatPositiveGapBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (low high extra cap : OTerm α),
    D B Γ (eqn high (add low (suc extra))) → D B Γ (ltF high cap) → D B Γ (ltF (suc extra) cap)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLeafBoundTargetsV1
