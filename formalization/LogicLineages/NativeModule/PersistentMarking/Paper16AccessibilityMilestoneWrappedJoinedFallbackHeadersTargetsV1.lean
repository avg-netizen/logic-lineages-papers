module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaContextOwnRunProof

/-! Physical positive fallback reports select their original source case. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFallbackHeadersTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTest)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (chosenFrame)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open SourceComputabilityFormulaSupportProof (numeral)

def OpenChosenFrameSourceAux : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q w r n : OTerm α),
    D B Γ (programGraph chosenFrame (suc n) ![q,w,r]) →
    D B Γ (bit sourceIsAux ![q,w,r])

def OpenTypedConstructorFallbackHeader : Prop :=
  ∀ (Ann : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q w r n : OTerm α),
    D B Γ (programGraph sourceIsAux z ![q,w,r]) →
    D B Γ (programGraph lambdaWitnessTest z ![q,w,r]) →
    D B Γ (programGraph (typedConstructorFrames Ann) (suc n) ![q,w,r]) →
    D B Γ (unary cellHead (numeral 4) q ⊔ unary cellHead (numeral 5) q)

def OpenFullTypedFallbackHeaders : Prop :=
  ∀ (Ann : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q w r n : OTerm α),
    D B Γ (programGraph (fullLambdaFallback (headOther (typedConstructorFrames Ann))) (suc n) ![q,w,r]) →
    D B Γ (programGraph chosenFrame (suc n) ![q,w,r] ⊔
      (unary cellHead (numeral 2) q ⊔ (unary cellHead (numeral 4) q ⊔ unary cellHead (numeral 5) q)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFallbackHeadersTargetsV1
