module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxImageTransportProof

/-! Two typed auxiliary parents whose children have the same actual
selected representatives retain the same original positive L output.
Both child classes are genuine packed least paths. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAuxiliarySharedLeastTargetsV1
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
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def OpenJoinedAuxiliarySharedLeast : Prop :=
  ∀ (s : Settings) (P : ExchangeImagePrograms) (base : Program 2) (T V TV fallback : Program 1),
    let Tg := selectedBiAuxType s T TV
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let C := measuredStrictCover V TV baseM
    let Q := joinedAuxiliaryWindow s base Tg V TV baseM
    let Base := joinedBiAuxBase s (structuralExchangeProgram P) base Tg V TV baseM
    let E := recursiveTypedMemo Base
    let L := memoFilteredLeast C Base s
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx dom cod f a g b f0 a0 selected : OTerm α),
      D B Γ (windowAt Q ctx cod (auxiliaryTerm dom cod f a)) →
      D B Γ (windowAt Q ctx cod (auxiliaryTerm dom cod g b)) →
      D B Γ (leastOnGraph C E s ctx (rawCons dom cod) f f0) →
      D B Γ (leastOnGraph C E s ctx (rawCons dom cod) g f0) →
      D B Γ (leastOnGraph C E s ctx dom a a0) →
      D B Γ (leastOnGraph C E s ctx dom b a0) →
      G B Γ L (suc selected) ![ctx,cod,auxiliaryTerm dom cod f a] →
      G B Γ L (suc selected) ![ctx,cod,auxiliaryTerm dom cod g b]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAuxiliarySharedLeastTargetsV1
