module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramHeadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildSelectionProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramOutcomeProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramHeadProofV1

open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof (fullAuxiliaryDecorator)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (singletonBound)
open NumberedWindowInternalLiteralSingletonDepthNumericProof (zeroDepthInstance)
open NumberedWindowInternalLiteralSingletonLambdaMachineProof (singletonLambda)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headOther)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (atomTypeFront)
open Paper16AccessibilityMilestoneRawDepthChildSelectionProofV2 (exact_HeadLambdaWindowWithLeastLaws)
open Paper16AccessibilityMilestoneBetaTargetProgramOutcomeProofV1 (exact_BetaTargetOutcomeOnLiteralWindow)
open Paper16AccessibilityMilestoneBetaTargetProgramHeadTargetsV1

theorem exact_HeadLambdaWindowWithBetaOutcome : HeadLambdaWindowWithBetaOutcome := by
  intro S K closed
  obtain ⟨A,H,seed,V₀,leaves,other,base₀,T,baseM₀,L₀,X,vaFit,hFit,seedFit,shiftFit,depthFit,fit,
    rawEq,scalarEq,core,guard,leastCode,L₀Code,transport,selected,guards,rules⟩ :=
    exact_HeadLambdaWindowWithLeastLaws S K closed
  let s := fixed S K
  let V := variableFrontSyntax A.typeGuard (selectedValidity V₀)
  let Va := unitAuxSyntax V A.typeGuard
  let baseM := namedMeasureBase baseM₀
  let Tg := selectedBiAuxType s T A.typeGuard
  let base := variableFrontWindow Tg (lambdaClipWindow (atomTypeFront base₀))
  let shift := shiftHitLiterals Va H
  let U := zeroDepthInstance (singletonLambda Va shift (singletonBound Va shift seed))
  let C := measuredStrictCover V A.typeGuard baseM
  let Q := joinedAuxiliaryWindow s base Tg V A.typeGuard baseM
  have leastEq : A.least = guardedLeast (headerLeast (fullAuxiliaryDecorator L₀)) := by
    simpa only [memoFilteredLeast,L₀Code] using leastCode
  refine ⟨A,H,seed,V₀,leaves,other,base₀,T,baseM₀,L₀,X,vaFit,hFit,seedFit,shiftFit,depthFit,fit,
    rawEq,scalarEq,core,guard,leastCode,L₀Code,transport,selected,guards,fun c => ?_⟩
  exact ⟨rules c, exact_BetaTargetOutcomeOnLiteralWindow S K (sourceWindow K) A s C Q L₀
    U base base (headFrontLeaf leaves) (lambdaFallback (headOther other)) Tg Va Tg
    rawEq leastEq scalarEq c⟩

#print axioms exact_HeadLambdaWindowWithBetaOutcome

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramHeadProofV1
