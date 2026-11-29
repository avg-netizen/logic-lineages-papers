module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneFiniteGuardedTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteFrontOpenRowsProofV5
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramOutcomeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV7

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildApplicationProofV1

/-! Frozen target SHA-256
29dc976571294b2456f25d79c2ea5c0adf93a426b79893068abeeebf8c4c6355.
Same finite A, actual shape derivation, and nine unchanged residual laws. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneFiniteGuardedProofV1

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

open Paper16AccessibilityMilestoneRawDepthChildFiniteFrontOpenRowsProofV5
  (exact_FiniteFrontLiteralWindowOpenRows)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)
open Paper16AccessibilityMilestoneFiniteGuardedTargetsV1

open Paper16AccessibilityMilestoneRawDepthChildShapeProofV1 (exact_ConcreteRawDepthShape)
open Paper16AccessibilityMilestoneRawDepthChildApplicationProofV1 (exact_FixedTypeCodeList)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV7 (selectedStack)

theorem exact_FiniteGuardedAllTerms : FiniteGuardedAllTerms := by
  intro front frontFit S K closed
  obtain ⟨A,H,seed,V₀,leaves,other,base₀,T,baseM₀,L₀,X,vaFit,hFit,seedFit,shiftFit,depthFit,fit,
    rawEq,scalarEq,core,guard,leastCode,L₀Code,transport,selected,guards,windowFit,leastFit,header,ground,
    stored0,stored1,stored3,each⟩ := exact_FiniteFrontLiteralWindowOpenRows front frontFit S K closed
  let s := fixed S K
  let V := variableFrontSyntax A.typeGuard (selectedValidity V₀)
  let Va := unitAuxSyntax V A.typeGuard
  let baseM := namedMeasureBase baseM₀
  let Tg := selectedBiAuxType s T A.typeGuard
  let oldBase := variableFrontWindow Tg (lambdaClipWindow (atomTypeFront base₀))
  let base := finiteResultBase s oldBase
  let shift := shiftHitLiterals Va H
  let U := zeroDepthInstance (singletonLambda Va shift (singletonBound Va shift seed))
  let C := measuredStrictCover V A.typeGuard baseM
  let Q := joinedAuxiliaryWindow s base Tg V A.typeGuard baseM
  have leastEq : A.least = guardedLeast (headerLeast (fullAuxiliaryDecorator L₀)) := by
    simpa only [memoFilteredLeast,L₀Code] using leastCode
  refine ⟨A,L₀,U,Q,windowFit,leastFit,guard,fun c => ?_⟩
  obtain ⟨joined,fresh,freshSeed,typing,typedAll,general,_,_,groundNotLambda,shapeCases,_,bound,lam,_,_,_⟩ := each c
  have outcome := exact_BetaTargetOutcomeOnLiteralWindow S K (sourceWindow K) A s C Q L₀
    U base base (headFrontLeaf (front leaves)) (lambdaFallback (headOther other)) Tg Va Tg
    rawEq leastEq scalarEq c
  refine ⟨joined,typing,bound,lam,general,typedAll,outcome,?_⟩
  intro stackCore baseFuel extrasFuel
  have shapeLaw := exact_ConcreteRawDepthShape S K (sourceWindow K) A s X oldBase T V baseM
    scalarEq leastCode transport selected guards (exact_FixedTypeCodeList S K)
    stored0 stored1 stored3 c (selectedStack A Q stackCore) rfl rfl rfl
    shapeCases typing groundNotLambda
  refine ⟨shapeLaw, fun rows => ?_⟩
  exact Paper16AccessibilityMilestoneSelectedProgramsProofV7.exact_SelectedAllTerms
    S K (sourceWindow K) A L₀ U c Q stackCore baseFuel extrasFuel closed guard joined typing
    bound lam general shapeLaw outcome typedAll rows

#print axioms exact_FiniteGuardedAllTerms

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneFiniteGuardedProofV1
