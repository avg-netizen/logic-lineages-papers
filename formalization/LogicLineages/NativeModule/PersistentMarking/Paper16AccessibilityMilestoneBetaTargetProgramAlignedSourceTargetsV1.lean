module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxImageTransportProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoLeastLawsProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictImageRetapeProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramAlignedSourceTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredPlainLiftProof (ParentTypeEvidence)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (MemoSelectedReports memoFilteredLeast)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (CanReverse)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn leastOnGraph)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof (childGuardedLeast)

/-- Rebuild the actual raw application source from the two aligned
child least reports. The raw representatives have the same original
parent minimum as the canonical operand pair, which supplies the
physical source required by the searched beta certificate. -/
def AlignedSourceReports : Prop :=
  ∀ (s : Settings) (X base : Program 2) (T V TV baseM : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx dom cod f a fn arg chosen : OTerm α),
    let C := measuredStrictCover V TV baseM
    let Q := joinedAuxiliaryWindow s base T V TV baseM
    let Base := joinedBiAuxBase s X base T V TV baseM
    let E := recursiveTypedMemo Base
    let L₀ := packedLeastOn C E s
    let q := auxiliaryTerm dom cod f a
    CanReverse Base → WindowEndpoints Q E → Preserves E L₀ → MemoSelectedReports C s Base →
    ParentTypeEvidence s T TV B Γ dom cod →
    D B Γ (windowAt Q ctx (rawCons dom cod) fn) →
    D B Γ (windowAt Q ctx dom arg) →
    D B Γ (programGraph (childGuardedLeast L₀) (suc fn) ![ctx,rawCons dom cod,f]) →
    D B Γ (programGraph (childGuardedLeast L₀) (suc arg) ![ctx,dom,a]) →
    D B Γ (leastOnGraph C E s ctx cod (auxiliaryTerm dom cod fn arg) chosen) →
    D B Γ (windowAt Q ctx cod q) ∧
      D B Γ (unary (unitAuxSyntax V TV) (suc z) q) ∧
      D B Γ (programGraph (memoFilteredLeast C Base s) (suc chosen) ![ctx,cod,q])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramAlignedSourceTargetsV1

