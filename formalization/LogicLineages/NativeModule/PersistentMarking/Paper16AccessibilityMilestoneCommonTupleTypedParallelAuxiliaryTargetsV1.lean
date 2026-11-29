module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionTargetsV1

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxImageTransportProof

/-! Typed auxiliary branch of actual paired parallel induction.
Strict physical child pairs supply both common selected child classes;
no auxiliary multiple-child relation is identified with a single edge. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedParallelAuxiliaryTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralPackedLeastOnProof (leastOnGraph)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePair (pairTerm)
open Paper16AccessibilityMilestoneCommonTupleTypedParallelInductionTargetsV1 (typedParallelBelow)
open Paper16AccessibilityMilestoneSharedExchangeHeterogeneousMatrixTargetsV1 (imageRelation)
open Paper16AccessibilityMilestoneSharedExchangeParallelRelationTargetsV2 (parallelRelation)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms imageExchange)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def OpenJoinedParallelAuxiliaryStep : Prop :=
  ∀ (s : Settings) (P : ExchangeImagePrograms) (base : Program 2) (T V TV fallback : Program 1),
    let Tg := selectedBiAuxType s T TV
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let C := measuredStrictCover V TV baseM
    let Q := joinedAuxiliaryWindow s base Tg V TV baseM
    let Base := joinedBiAuxBase s (structuralExchangeProgram P) base Tg V TV baseM
    let E := recursiveTypedMemo Base
    let L := memoFilteredLeast C Base s
    let Raw := imageExchange P true
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx dom cod f a g b selected : OTerm α),
      D B Γ (typedParallelBelow Q L Raw
        (pairTerm (auxiliaryTerm dom cod f a) (auxiliaryTerm dom cod g b))) →
      D B Γ (windowAt Q ctx cod (auxiliaryTerm dom cod f a)) →
      D B Γ (windowAt Q ctx cod (auxiliaryTerm dom cod g b)) →
      D B Γ (imageRelation (parallelRelation Raw) true f g) →
      D B Γ (imageRelation (parallelRelation Raw) true a b) →
      G B Γ L (suc selected) ![ctx,cod,auxiliaryTerm dom cod f a] →
      G B Γ L (suc selected) ![ctx,cod,auxiliaryTerm dom cod g b]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedParallelAuxiliaryTargetsV1
