module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBetaTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRawIntroTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationFrontendTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafOpenProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoLeastLawsProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRawBetaIntroTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary rawCons)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (betaTarget)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralEdgeOnCoverProof (KeepsCover)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (applicationAddress)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1 (searchedBeta)

/-- A literal raw beta source with aligned operand classes supplies a
searched beta target at its actual selected address. The original
scratch bound, guarded application, and physical hop all accept. -/
def SearchedRawBetaIntroOnConstructorWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (C : Program 3) (Base : Program 4) (U rawBase base : Program 2)
    (leaves : Nat → Program 3) (other : Program 3) (rawT V T : Program 1)
    (W₀ : Program 3) (Qc : ConstructorPrograms),
    let leaf := withBetaLeaf V U leaves
    let Z := strictSealedWindow C s base T
    let old := coveredMemoWindow C s rawBase rawT V
    A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar W₀ A.least
      (chosenH A.probes W) Qc (guardedRaw (strictDualRaw C s leaf other rawBase base rawT V T)) →
    A.least = memoFilteredLeast C Base s →
    KeepsCover C s (recursiveTypedMemo Base) →
    ∀ (c : Nat) (α : Type) (Γ : List (Formula α))
      (x u t y ctx result dom cod fn arg f a body r before after : OTerm α),
    let seed := auxiliaryTerm dom cod fn arg
    let q := auxiliaryTerm dom cod f a
    D A.presentation c Γ (parsedApplicationInputs x u ctx result dom cod fn arg) →
    D A.presentation c Γ (programGraph (applicationAddress A.least) t ![x,u,y]) →
    D A.presentation c Γ (programGraph (windowApp A) (suc z) ![x,u,t]) →
    D A.presentation c Γ (addressReport t ctx cod before) →
    D A.presentation c Γ (addressReport y ctx cod after) →
    D A.presentation c Γ (unary A.scalar (suc z) y) →
    D A.presentation c Γ (unary A.contextGuard (suc z) ctx) →
    D A.presentation c Γ (unary A.typeGuard (suc z) cod) →
    D A.presentation c Γ (eqn f (rawLambdaTerm dom body)) →
    D A.presentation c Γ (programGraph U (suc r) ![a,body]) →
    D A.presentation c Γ (unary V (suc z) q) →
    D A.presentation c Γ (unary V (suc z) r) →
    D A.presentation c Γ (windowAt old ctx cod q) →
    D A.presentation c Γ (windowAt old ctx cod r) →
    D A.presentation c Γ (windowAt Z ctx cod q) →
    D A.presentation c Γ (windowAt Z ctx cod r) →
    D A.presentation c Γ (programGraph A.least (suc before) ![ctx,cod,seed]) →
    D A.presentation c Γ (programGraph A.least (suc before) ![ctx,cod,q]) →
    D A.presentation c Γ (programGraph A.least (suc after) ![ctx,cod,r]) →
    D A.presentation c Γ (betaTarget (searchedBeta A C s U) x u y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRawBetaIntroTargetsV1
