module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedBridgeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedIntroTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2

/-! The two searched-beta alignment directions from the original
`LambdaInvariantRows` on the actual constructor extension. The searched
checker uses that window's physical hop, and the destination remains its
actual selected least. These statements concern the beta root itself. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBetaTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralEnrichedEdgeProof (D)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (CanReverse)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof (fullAuxiliaryDecorator)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedBridgeTargetsV1 (SearchedOutcomeTarget)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedOutcomeTargetsV1 (SearchedTargetOutcome)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def ConstructorBetaIntro : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (cv tv i : Program 1) (W₀ L : Program 3)
    (H : Program 2) (Qc : ConstructorPrograms) (old : Program 5) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (ctx ty q r : OTerm α),
    D B Γ (programGraph old (suc z) ![ctx,ty,q,rootWitnessTerm betaPayload,r]) →
    D B Γ (programGraph (constructorExt S K C cv tv i W₀ L H Qc old) (suc z)
      ![ctx,ty,q,rootWitnessTerm betaPayload,r])

def SearchedTargetOutcomeOnConstructorWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (C AW L₀ : Program 3) (U rawBase base : Program 2)
    (leaf : Nat → Program 3) (other : Program 3) (rawT V T : Program 1)
    (W₀ : Program 3) (Qc : ConstructorPrograms),
    A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar W₀ A.least
      (chosenH A.probes W) Qc
      (guardedRaw (strictDualRaw C s (withBetaLeaf V U leaf) other rawBase base rawT V T)) →
    A.least = guardedLeast (headerLeast (fullAuxiliaryDecorator L₀)) →
    A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard AW A.least) (finiteCodes W) →
    ∀ c : Nat, SearchedTargetOutcome A L₀ C s U c

def SearchedOutcomeTargetOnConstructorWindow : Prop :=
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
    CanReverse Base → WindowEndpoints Q E → Preserves E L₀ → MemoSelectedReports C s Base →
    OpenRankTypeGuards W Tg A.typeGuard →
    ∀ c : Nat, SearchedOutcomeTarget A L₀ C s U c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBetaTargetsV1
