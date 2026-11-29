module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedArithmeticTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedApplicationCasesTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypedRowsTargetsV2

/-! Original joined rules in one installed source body. Actual fresh probes and
input guards come from the installed tuple. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedInstalledRulesTargetsV2

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalAtomicRefinement (bottomSource freeSource)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralBetaApplicationComputabilityProof (BetaApplicationCases ApplicationOutput)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralConcreteStrictMeasuredInversionProof (InstalledNeutralInversion)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (CanReverse)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalNeutralFactsTargets (Arithmetic)
open NumberedWindowInternalPullbackTargets (ForwardRule)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (JoinedAt windowApp windowHop)
open Paper16AccessibilityMilestoneWrappedJoinedBodyReattachTargetsV2 (ChildRawReattachmentAt)

def JoinedAtFromArithmetic : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (P : List ProbeTy) (A : InstalledWindow S K P)
    (L₀ : Program 3) (U : Program 2) (c : Nat),
    let p := windowApp A
    let h := windowHop A
    A.probes.applicationGuard = p →
    InstalledNeutralInversion A.presentation p h c →
    Arithmetic A.presentation p h neutralSource bottomSource freeSource c →
    ForwardRule A.presentation p c →
    ApplicationOutput A.presentation p neutralSource c →
    BetaApplicationCases A.presentation p h L₀ A.least A.scalar bottomSource U c →
    JoinedAt A L₀ U c

def JoinedAtFromBodyChildReattachment : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (P : List ProbeTy) (A : InstalledWindow S K P)
    (s : Settings) (X base U : Program 2) (T V baseM : Program 1) (leaves : Nat → Program 3)
    (other W₀ : Program 3) (Qc : ConstructorPrograms),
    let Tg := selectedBiAuxType s T A.typeGuard
    let C := measuredStrictCover V A.typeGuard baseM
    let Q := joinedAuxiliaryWindow s base Tg V A.typeGuard baseM
    let Base := joinedBiAuxBase s X base Tg V A.typeGuard baseM
    let E := recursiveTypedMemo Base
    let L₀ := packedLeastOn C E s
    let leaf := withBetaLeaf (unitAuxSyntax V A.typeGuard) U leaves
    let old := selectedJoinedRaw s base Tg V A.typeGuard baseM leaf other
    A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar W₀ A.least
      (chosenH A.probes P) Qc old →
    A.least = memoFilteredLeast C Base s →
    A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q A.least) (finiteCodes P) →
    CanReverse Base → WindowEndpoints Q E → Preserves E L₀ → MemoSelectedReports C s Base →
    OpenRankTypeGuards P Tg A.typeGuard →
    A.probes.applicationGuard = windowApp A →
    ∀ c : Nat, ChildRawReattachmentAt (sourceBody A.presentation c) old A.raw →
      ForwardRule A.presentation (windowApp A) c →
      ApplicationOutput A.presentation (windowApp A) neutralSource c →
      JoinedAt A L₀ U c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedInstalledRulesTargetsV2
