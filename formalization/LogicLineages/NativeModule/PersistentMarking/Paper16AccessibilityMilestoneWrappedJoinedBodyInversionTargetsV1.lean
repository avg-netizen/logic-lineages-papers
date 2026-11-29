module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedInversionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBodyReattachTargetsV2

/-! The original installed neutral inversion at the one actual checker
body, using reattachment only under that same body. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBodyInversionTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralEnrichedEdgeProof (D)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (CanReverse)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

open NumberedWindowInternalLiteralBetaApplicationComputabilityProof (BetaApplicationCases)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralConcreteStrictMeasuredInversionProof (InstalledNeutralInversion)
open NumberedWindowInternalLiteralFunctionGuardInversionProof (Parts)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathSuccessfulAdvanceTargets (hopCalls)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowHop)
open Paper16AccessibilityMilestoneWrappedJoinedForwardTargetsV1 (RawFunctionExtension)
open NumberedWindowInternalAtomicRefinement (bottomSource)

/-- The open raw condition at an actual function-context child. -/
open ID1Completion.SourcePresentation (sourceBody)
open Paper16AccessibilityMilestoneWrappedJoinedBodyReattachTargetsV2 (ChildRawReattachmentAt)

def NeutralInversionFromBodyChildReattachment : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (P : List ProbeTy) (A : InstalledWindow S K P)
    (s : Settings) (X base : Program 2) (T V baseM : Program 1) (leaf : Nat → Program 3)
    (other W₀ : Program 3) (Qc : ConstructorPrograms),
    let Tg := selectedBiAuxType s T A.typeGuard
    let C := measuredStrictCover V A.typeGuard baseM
    let Q := joinedAuxiliaryWindow s base Tg V A.typeGuard baseM
    let Base := joinedBiAuxBase s X base Tg V A.typeGuard baseM
    let E := recursiveTypedMemo Base
    let L₀ := packedLeastOn C E s
    let old := selectedJoinedRaw s base Tg V A.typeGuard baseM leaf other
    A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar W₀ A.least
      (chosenH A.probes P) Qc old →
    A.least = memoFilteredLeast C Base s →
    A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q A.least) (finiteCodes P) →
    CanReverse Base → WindowEndpoints Q E → Preserves E L₀ → MemoSelectedReports C s Base →
    OpenRankTypeGuards P Tg A.typeGuard →
    ∀ c : Nat, ChildRawReattachmentAt (sourceBody A.presentation c) old A.raw →
      InstalledNeutralInversion A.presentation (applicationGuard A.scalar A.least) (windowHop A) c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBodyInversionTargetsV1
