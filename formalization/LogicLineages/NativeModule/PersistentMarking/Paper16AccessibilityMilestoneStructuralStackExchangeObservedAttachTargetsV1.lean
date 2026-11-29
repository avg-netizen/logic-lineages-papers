module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMeasuredAttachTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxObserversTargetsV1

/-! Reattach the actual structural raw edge, supplying the original guards in the object proof. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (exchangeColumn rawExchangeBag)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def structuralExchangeProgram (P : ExchangeImagePrograms) : Program 2 :=
  exchangeColumn true (imageSyntax P true) P.head P.declaration rawExchangeBag

def OpenObservedJoinedMeasuredNonAuxAttach : Prop :=
  ∀ (s : Settings) (P : ExchangeImagePrograms) (base : Program 2) (T V TV baseM : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty a b measure : OTerm α),
    let X := structuralExchangeProgram P
    let Va := unitAuxSyntax V TV
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    let E := recursiveTypedMemo (joinedBiAuxBase s X base T V TV baseM)
    D B Γ (ltF z (pairTerm a b)) → D B Γ (ltF z (pairTerm b a)) →
    D B Γ (unary termShape z a) →
    G B Γ (imageExchange P true) (suc z) ![a,b] →
    G B Γ (imageExchange P true) (suc z) ![b,a] →
    D B Γ (unary (imageSyntax P true) (suc z) a) →
    D B Γ (unary (imageSyntax P true) (suc z) b) →
    D B Γ (unary Va (suc z) a) → D B Γ (unary Va (suc z) b) →
    D B Γ (unary (chosenMeasure baseM) measure a) →
    D B Γ (unary (chosenMeasure baseM) measure b) →
    D B Γ (windowAt Q ctx ty a) → D B Γ (windowAt Q ctx ty b) →
    D B Γ (acceptEdge E ctx ty a b)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1
