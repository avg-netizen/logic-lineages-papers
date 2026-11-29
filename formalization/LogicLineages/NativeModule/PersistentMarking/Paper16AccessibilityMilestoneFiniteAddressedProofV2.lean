module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneFiniteAddressedTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildBoundSyntaxFrontOpenRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedOutcomeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedBridgeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV10

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildApplicationProofV1

/-! Frozen target SHA-256
29e40621ecce777c22e44fe9dfc71eae48797ecf36931179e9820731bb8aeacd.
Same finite A, actual shape derivation, and seven unchanged residual laws. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneFiniteAddressedProofV2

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
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV10 (SuppliedBetaRows)

open Paper16AccessibilityMilestoneRawDepthChildBoundSyntaxFrontOpenRowsProofV1
  (exact_BoundSyntaxFrontLiteralWindowOpenRows)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)
open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackBoundExchangeTargetsV1 (boundEdgeFront)
open Paper16AccessibilityMilestoneFiniteAddressedTargetsV2

open Paper16AccessibilityMilestoneRawDepthChildShapeProofV1 (exact_ConcreteRawDepthShape)
open Paper16AccessibilityMilestoneRawDepthChildApplicationProofV1 (exact_FixedTypeCodeList)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV10 (selectedStack)

theorem exact_FiniteAddressedAllTerms : FiniteAddressedAllTerms := by
  intro front frontFit S K closed
  obtain ⟨A,H,seed,V₀,leaves,other,base₀,T,baseM₀,L₀,X,vaFit,hFit,seedFit,shiftFit,depthFit,fit,
    rawEq,scalarEq,core,guard,leastCode,L₀Code,transport,selected,guards,windowFit,leastFit,rawCalibration,observed,header,ground,
    stored0,stored1,stored3,each⟩ := exact_BoundSyntaxFrontLiteralWindowOpenRows front frontFit S K closed
  let s := fixed S K
  let V := variableFrontSyntax A.typeGuard (selectedValidity (boundSyntax A.typeGuard V₀))
  let Va := unitAuxSyntax V A.typeGuard
  let baseM := namedMeasureBase baseM₀
  let Tg := selectedBiAuxType s T A.typeGuard
  let inner := lambdaClipWindow (atomTypeFront base₀)
  let oldBase := variableFrontWindow Tg (boundFrontWindow Tg inner)
  let base := finiteResultBase s oldBase
  let shift := shiftHitLiterals Va H
  let U := zeroDepthInstance (singletonLambda Va shift (singletonBound Va shift seed))
  let C := measuredStrictCover V A.typeGuard baseM
  let Q := joinedAuxiliaryWindow s base Tg V A.typeGuard baseM
  have leastEq : A.least = guardedLeast (headerLeast (fullAuxiliaryDecorator L₀)) := by
    simpa only [memoFilteredLeast,L₀Code] using leastCode
  let bt := searchedBeta A C s U
  let cfg : Paper16AccessibilityMilestoneSelectedProgramsTargetsV10.SelectedBoundWindow A Q := {
    s := s
    X := boundEdgeFront X
    inner := inner
    T := T
    V₀ := V₀
    M := baseM₀
    slotGuard_eq := rfl
    scalar_eq := scalarEq
    least_eq := leastCode
    types_eq := exact_FixedTypeCodeList S K
    guards := guards
    selected := selected
    observer := observed
  }
  refine ⟨A,L₀,U,Q,bt,cfg,windowFit,leastFit,guard,fun c => ?_⟩
  obtain ⟨joined,fresh,freshSeed,typing,typedAll,general,_,_,groundNotLambda,shapeCases,_,bound,lam,_,_,_⟩ := each c
  have backward := exact_SearchedBetaOutcomeOnLiteralWindow S K (sourceWindow K) A s C Q L₀
    U base base (headFrontLeaf (front leaves)) (lambdaFallback (headOther other)) Tg Va Tg
    rawEq leastEq scalarEq c
  have forward := exact_SearchedOutcomeTargetOnLiteralWindow S K (sourceWindow K) A s (boundEdgeFront X)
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
  intro stackSeed baseFuel extrasFuel
  have shapeLaw := exact_ConcreteRawDepthShape S K (sourceWindow K) A s (boundEdgeFront X) oldBase T V baseM
    scalarEq leastCode transport selected guards (exact_FixedTypeCodeList S K)
    stored0 stored1 stored3 c (selectedStack A Q stackSeed) rfl rfl rfl
    shapeCases typing groundNotLambda
  refine ⟨shapeLaw, fun rows => ?_⟩
  exact Paper16AccessibilityMilestoneSelectedProgramsProofV10.exact_SelectedAllTerms
    S K (sourceWindow K) A L₀ U c Q bt stackSeed baseFuel extrasFuel cfg closed guard joined typing
    bound lam general shapeLaw betaRows typedAll rows

#print axioms exact_FiniteAddressedAllTerms

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneFiniteAddressedProofV2
