module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastTargetsV1

/-! The original filtered representative is preserved by the actual
structural exchange in the joined measured typed window. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeConcreteClassTransportTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def OpenActualJoinedStructuralNonAuxClassTransport : Prop :=
  ∀ (s : Settings) (P : ExchangeImagePrograms) (base : Program 2) (T V TV fallback : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty a b measure k : OTerm α),
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let X := structuralExchangeProgram P
    let Va := unitAuxSyntax V TV
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    let C := measuredStrictCover V TV baseM
    let Base := joinedBiAuxBase s X base T V TV baseM
    let L := memoFilteredLeast C Base s
    D B Γ (ltF z (pairTerm a b)) → D B Γ (ltF z (pairTerm b a)) →
    D B Γ (unary termShape z a) →
    G B Γ (imageExchange P true) (suc z) ![a,b] →
    G B Γ (imageExchange P true) (suc z) ![b,a] →
    D B Γ (unary (imageSyntax P true) (suc z) a) →
    D B Γ (unary (imageSyntax P true) (suc z) b) →
    D B Γ (unary Va (suc z) a) → D B Γ (unary Va (suc z) b) →
    D B Γ (unary (chosenMeasure baseM) measure a) →
    D B Γ (windowAt Q ctx ty a) → D B Γ (windowAt Q ctx ty b) →
    D B Γ (programGraph L (suc k) ![ctx,ty,a]) →
    D B Γ (programGraph L (suc k) ![ctx,ty,b])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeConcreteClassTransportTargetsV1
