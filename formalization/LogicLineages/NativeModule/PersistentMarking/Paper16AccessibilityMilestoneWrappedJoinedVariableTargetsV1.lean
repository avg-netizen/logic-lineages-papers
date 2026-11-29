module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRawBetaIntroTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedBridgeTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEnrichedCanonicalChildProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaShapeTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedVariableTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy ChildClosed)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar finiteCodes)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (betaTarget)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1 (searchedBeta)

open NumberedWindowInternalAtomicRefinement (freeSource)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (CarrierShapeCases)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

open Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2 (FreshRawInstance SearchedVariableTarget)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)

/-- The original `OpenRows.variableTarget` with the actual searched beta program of the
constructor-extended window. The permitted fresh argument, canonical application and
raw substitution are read in the same installed source body. -/
def SearchedVariableTargetOnConstructorWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (X base U : Program 2) (T V baseM : Program 1)
    (leaves : Nat → Program 3) (other W₀ : Program 3) (Qc : ConstructorPrograms),
    let Tg := selectedBiAuxType s T A.typeGuard
    let Va := unitAuxSyntax V A.typeGuard
    let C := measuredStrictCover V A.typeGuard baseM
    let Q := joinedAuxiliaryWindow s base Tg V A.typeGuard baseM
    let Base := joinedBiAuxBase s X base Tg V A.typeGuard baseM
    let E := recursiveTypedMemo Base
    let L₀ := packedLeastOn C E s
    A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar W₀ A.least
      (chosenH A.probes W) Qc
      (guardedRaw (strictDualRaw C s (withBetaLeaf Va U leaves) other base base Tg Va Tg)) →
    A.least = memoFilteredLeast C Base s →
    A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q A.least) (finiteCodes W) →
    WindowEndpoints Q E → Preserves E L₀ → MemoSelectedReports C s Base →
    OpenRankTypeGuards W Tg A.typeGuard → ChildClosed W →
    A.probes.applicationGuard = windowApp A →
    FreshRawInstance Q U →
    ∀ c : Nat, CarrierShapeCases A c Q → SearchedVariableTarget A C s U c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedVariableTargetsV1
