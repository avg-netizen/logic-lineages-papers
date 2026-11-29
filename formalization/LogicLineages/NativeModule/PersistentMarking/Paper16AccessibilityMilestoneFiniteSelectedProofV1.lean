module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneFiniteSelectedTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteOpenRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramOutcomeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV5

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneFiniteSelectedProofV1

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
open Paper16AccessibilityMilestoneBetaTargetProgramOutcomeProofV1 (exact_BetaTargetOutcomeOnLiteralWindow)

open Paper16AccessibilityMilestoneRawDepthChildFiniteOpenRowsProofV1
  (exact_FiniteHeadLiteralWindowOpenRows)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)
open Paper16AccessibilityMilestoneFiniteSelectedTargetsV1

theorem exact_FiniteSelectedAllTerms : FiniteSelectedAllTerms := by
  intro S K closed
  obtain ⟨A,H,seed,V₀,leaves,other,base₀,T,baseM₀,L₀,X,vaFit,hFit,seedFit,shiftFit,depthFit,fit,
    rawEq,scalarEq,core,guard,leastCode,L₀Code,transport,selected,guards,header,ground,
    stored0,stored1,stored3,each⟩ := exact_FiniteHeadLiteralWindowOpenRows S K closed
  let s := fixed S K
  let V := variableFrontSyntax A.typeGuard (selectedValidity V₀)
  let Va := unitAuxSyntax V A.typeGuard
  let baseM := namedMeasureBase baseM₀
  let Tg := selectedBiAuxType s T A.typeGuard
  let base := finiteResultBase s
    (variableFrontWindow Tg (lambdaClipWindow (atomTypeFront base₀)))
  let shift := shiftHitLiterals Va H
  let U := zeroDepthInstance (singletonLambda Va shift (singletonBound Va shift seed))
  let C := measuredStrictCover V A.typeGuard baseM
  let Q := joinedAuxiliaryWindow s base Tg V A.typeGuard baseM
  have leastEq : A.least = guardedLeast (headerLeast (fullAuxiliaryDecorator L₀)) := by
    simpa only [memoFilteredLeast,L₀Code] using leastCode
  refine ⟨A,L₀,U,guard,fun c => ?_⟩
  obtain ⟨joined,fresh,freshSeed,typing,typedAll,general,_,_,_,_,_,bound,lam,_,_,_⟩ := each c
  have outcome := exact_BetaTargetOutcomeOnLiteralWindow S K (sourceWindow K) A s C Q L₀
    U base base (headFrontLeaf leaves) (lambdaFallback (headOther other)) Tg Va Tg
    rawEq leastEq scalarEq c
  refine ⟨joined,typing,bound,lam,general,typedAll,outcome,?_⟩
  intro stackCore baseFuel extrasFuel rows
  exact Paper16AccessibilityMilestoneSelectedProgramsProofV5.exact_SelectedAllTerms
    S K (sourceWindow K) A L₀ U c stackCore baseFuel extrasFuel closed guard joined typing
    bound lam general outcome typedAll rows

#print axioms exact_FiniteSelectedAllTerms

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneFiniteSelectedProofV1
