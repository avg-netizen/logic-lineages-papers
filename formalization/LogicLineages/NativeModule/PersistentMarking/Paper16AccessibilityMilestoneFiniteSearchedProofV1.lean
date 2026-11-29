module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneFiniteSearchedTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteFrontOpenRowsProofV5
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedOutcomeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedBridgeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV8

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildApplicationProofV1

/-! Frozen target SHA-256
00f13f38cf2f24b76833ed8aaa74d47224b5a88bcb125fe4cb5ae64b4687bb23.
Same finite A, actual shape derivation, and eight unchanged residual laws. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneFiniteSearchedProofV1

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
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedOutcomeProofV1 (exact_SearchedBetaOutcomeOnLiteralWindow)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedBridgeProofV1 (exact_SearchedOutcomeTargetOnLiteralWindow)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingProofV1 (exact_SearchedBetaTyped)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1 (searchedBeta)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV8 (SuppliedBetaRows)

open Paper16AccessibilityMilestoneRawDepthChildFiniteFrontOpenRowsProofV5
  (exact_FiniteFrontLiteralWindowOpenRows)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)
open Paper16AccessibilityMilestoneFiniteSearchedTargetsV1

open Paper16AccessibilityMilestoneRawDepthChildShapeProofV1 (exact_ConcreteRawDepthShape)
open Paper16AccessibilityMilestoneRawDepthChildApplicationProofV1 (exact_FixedTypeCodeList)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV8 (selectedStack)

theorem exact_FiniteSearchedAllTerms : FiniteSearchedAllTerms := by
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
  let bt := searchedBeta A C s U
  refine ⟨A,L₀,U,Q,bt,windowFit,leastFit,guard,fun c => ?_⟩
  obtain ⟨joined,fresh,freshSeed,typing,typedAll,general,_,_,groundNotLambda,shapeCases,_,bound,lam,_,_,_⟩ := each c
  have backward := exact_SearchedBetaOutcomeOnLiteralWindow S K (sourceWindow K) A s C Q L₀
    U base base (headFrontLeaf (front leaves)) (lambdaFallback (headOther other)) Tg Va Tg
    rawEq leastEq scalarEq c
  have forward := exact_SearchedOutcomeTargetOnLiteralWindow S K (sourceWindow K) A s X
    base U T V baseM (headFrontLeaf (front leaves)) (lambdaFallback (headOther other))
    rawEq leastCode scalarEq transport.reverse transport.endpoints transport.stable selected guards c
  have betaRows : SuppliedBetaRows A L₀ U c bt := {
    targetTyped := exact_SearchedBetaTyped A L₀ C s U c typing joined
    targetOutcome := backward
    outcomeTarget := by
      simpa only [Paper16AccessibilityMilestoneBetaTargetProgramSearchedBridgeTargetsV1.SearchedOutcomeTarget,
        L₀Code] using forward
  }
  refine ⟨joined,typing,bound,lam,general,typedAll,betaRows,?_⟩
  intro stackCore baseFuel extrasFuel
  have shapeLaw := exact_ConcreteRawDepthShape S K (sourceWindow K) A s X oldBase T V baseM
    scalarEq leastCode transport selected guards (exact_FixedTypeCodeList S K)
    stored0 stored1 stored3 c (selectedStack A Q stackCore) rfl rfl rfl
    shapeCases typing groundNotLambda
  refine ⟨shapeLaw, fun rows => ?_⟩
  exact Paper16AccessibilityMilestoneSelectedProgramsProofV8.exact_SelectedAllTerms
    S K (sourceWindow K) A L₀ U c Q stackCore bt baseFuel extrasFuel closed guard joined typing
    bound lam general shapeLaw betaRows typedAll rows

#print axioms exact_FiniteSearchedAllTerms

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneFiniteSearchedProofV1
