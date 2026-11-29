module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapOrderTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1

/-! Bounds on the actual intermediate literal stamp terms and their
selected original memo coordinates. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatIntermediateBoundTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)

def OpenStatIntermediateBound : Prop :=
  ∀ (C : Program 3) (Base : Program 4) (s : Settings)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binders ctx ty head stored stamp high bs es candidate original dst cap : OTerm α),
    D B Γ (ltF stamp (suc high)) → D B Γ (ltF original cap) →
    D B Γ (statLambdaWrapGraph candidate binders (labelOutput head stored stamp bs es)) →
    D B Γ (statLambdaWrapGraph original binders (labelOutput head stored high bs es)) →
    D B Γ (programGraph (memoFilteredLeast C Base s) (suc dst) ![ctx,ty,candidate]) →
    D B Γ (ltF candidate cap) ∧ D B Γ (ltF dst cap)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatIntermediateBoundTargetsV1
