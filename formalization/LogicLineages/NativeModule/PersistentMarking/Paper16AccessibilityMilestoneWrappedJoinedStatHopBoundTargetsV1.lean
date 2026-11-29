module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatIntermediateBoundTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeTargets

/-! Mark and Lower use the actual original sparse hop bound. Lower
supplies its raw and selected-key bounds from the original high stamp. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatHopBoundTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalSparsePathEnvelopeTargets (hopCodeTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)

def OpenStatLiteralHopBound : Prop :=
  ∀ (C : Program 3) (Base : Program 4) (s : Settings)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r dst cap witnessBound : OTerm α),
    D B Γ (ltF q cap) → D B Γ (ltF r cap) →
    D B Γ (programGraph (memoFilteredLeast C Base s) (suc dst) ![ctx,ty,r]) →
    D B Γ (ltF w (suc witnessBound)) →
    D B Γ (ltF (hopCodeTerm dst q w r) (suc (hopCodeTerm cap cap witnessBound cap)))

def OpenStatLowerHopBound : Prop :=
  ∀ (C : Program 3) (Base : Program 4) (s : Settings)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binders ctx ty head stored stamp high bs es q w r original src dst cap witnessBound : OTerm α),
    D B Γ (ltF (suc stamp) (suc high)) → D B Γ (ltF original cap) →
    D B Γ (statLambdaWrapGraph q binders (labelOutput head stored (suc stamp) bs es)) →
    D B Γ (statLambdaWrapGraph r binders (labelOutput head stored stamp bs es)) →
    D B Γ (statLambdaWrapGraph original binders (labelOutput head stored high bs es)) →
    D B Γ (programGraph (memoFilteredLeast C Base s) (suc src) ![ctx,ty,q]) →
    D B Γ (programGraph (memoFilteredLeast C Base s) (suc dst) ![ctx,ty,r]) →
    D B Γ (ltF w (suc witnessBound)) →
    D B Γ (ltF (hopCodeTerm dst q w r) (suc (hopCodeTerm cap cap witnessBound cap)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatHopBoundTargetsV1
