module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeConcreteAttachTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoLeastLawsProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictMeasuredScratchProof

/-! Stability of the original filtered least representative on the same
joined structural recursive memo and original measured cover. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (CanReverse)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def JoinedStructuralLeastLaws : Prop :=
  ∀ (s : Settings) (P : ExchangeImagePrograms) (base : Program 2) (T V TV fallback : Program 1),
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let X := structuralExchangeProgram P
    let C := measuredStrictCover V TV baseM
    let W := joinedAuxiliaryWindow s base T V TV baseM
    let Base := joinedBiAuxBase s X base T V TV baseM
    let E := recursiveTypedMemo Base
    CanReverse Base ∧ WindowEndpoints W E ∧ Preserves E (packedLeastOn C E s) ∧ MemoSelectedReports C s Base

def OpenJoinedStructuralFilteredLeast : Prop :=
  ∀ (s : Settings) (P : ExchangeImagePrograms) (base : Program 2) (T V TV fallback : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty a b k : OTerm α),
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let C := measuredStrictCover V TV baseM
    let Base := joinedBiAuxBase s (structuralExchangeProgram P) base T V TV baseM
    let E := recursiveTypedMemo Base
    let L := memoFilteredLeast C Base s
    D B Γ (acceptEdge E ctx ty a b) →
    D B Γ (programGraph L (suc k) ![ctx,ty,a]) →
    D B Γ (programGraph L (suc k) ![ctx,ty,b])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastTargetsV1
