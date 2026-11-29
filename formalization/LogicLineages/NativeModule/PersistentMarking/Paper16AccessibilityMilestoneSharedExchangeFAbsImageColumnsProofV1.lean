module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMappedAppendProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixShiftProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (valueUnique outputTransport)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1 (exact_MatrixProjectedLambda)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1 (exact_MatrixProjectedNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (fAbsLambdaTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeFAbsMappedAppendProofV1 (exact_OpenFAbsMappedAppend)
open Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixShiftProofV1 (exact_OpenFAbsMatrixShiftReplay)

attribute [local irreducible] programGraph

set_option maxHeartbeats 320000 in
theorem exact_OpenFAbsImageColumnsReplay : OpenFAbsImageColumnsReplay := by
  intro F Decl TV HV B α Γ arg depth f dom cod label bs es liftedBs liftedEs fullEs parsed joined singleton
    left right nextBs nextEs nextLiftedBs nextLiftedEs nextFullEs shiftedBs shiftedEs oldImage parsedImage joinedImage H M
    typedArg oldShiftBs oldShiftEs oldParse oldWhole binder originalAppend leftColumn rightColumn columns
    newShiftBs newShiftEs actualSource actualLifted actualWhole
  let q := labelOutput f (rawCons dom cod) (suc label) bs es
  let q' := labelOutput f (rawCons dom cod) (suc label) nextBs nextEs
  let r := fAbsLambdaTerm f dom cod label liftedBs fullEs
  let r' := fAbsLambdaTerm f dom cod label nextLiftedBs nextFullEs
  let body := labelOutput f cod label liftedBs fullEs
  let body' := labelOutput f cod label nextLiftedBs nextFullEs
  have leftKnown : D B Γ (matrixColumnReport true M arg depth q q') :=
    exact_MatrixProjectedNumbered M B α Γ arg depth f (rawCons dom cod) (suc label)
      bs es nextBs nextEs columns.sourceBase columns.sourceExtras
  have bodyKnown : D B Γ (matrixColumnReport true M arg (suc depth) body body') :=
    exact_MatrixProjectedNumbered M B α Γ arg (suc depth) f cod label
      liftedBs fullEs nextLiftedBs nextFullEs columns.liftedBase columns.wholeExtras
  have rightKnown : D B Γ (matrixColumnReport true M arg depth r r') :=
    exact_MatrixProjectedLambda M arg depth dom body body' bodyKnown
  have qEq := (valueUnique (singletonMatrixValue M) (suc left) (suc q') ![arg,depth,q] leftColumn leftKnown).map cancelSuc
  have rEq := (valueUnique (singletonMatrixValue M) (suc right) (suc r') ![arg,depth,r] rightColumn rightKnown).map cancelSuc
  have bEq := exact_OpenFAbsMatrixShiftReplay F Decl TV HV false B α Γ bs arg depth liftedBs
    nextLiftedBs nextBs shiftedBs typedArg oldShiftBs columns.liftedBase columns.sourceBase newShiftBs
  have eEq := exact_OpenFAbsMatrixShiftReplay F Decl TV HV false B α Γ es arg depth liftedEs
    nextLiftedEs nextEs shiftedEs typedArg oldShiftEs columns.liftedExtras columns.sourceExtras newShiftEs
  let R := matrixArgumentValue matrixShiftBound
  have bShift : D B Γ (matrixColumnReport false matrixShiftBound (suc z) z nextBs nextLiftedBs) :=
    outputTransport R shiftedBs nextLiftedBs ![suc z,z,nextBs]
      (bEq.map symm) newShiftBs
  have eShift : D B Γ (matrixColumnReport false matrixShiftBound (suc z) z nextEs nextLiftedEs) :=
    outputTransport R shiftedEs nextLiftedEs ![suc z,z,nextEs]
      (eEq.map symm) newShiftEs
  have splice := exact_OpenFAbsMappedAppend H B α Γ arg depth dom liftedEs fullEs nextLiftedEs nextFullEs
    parsed singleton joined parsedImage joinedImage oldParse oldWhole binder originalAppend
    columns.liftedExtras columns.wholeExtras actualLifted actualWhole
  exact ⟨qEq,rEq,actualSource,bShift,eShift,actualLifted,actualWhole,binder,splice⟩

#print axioms exact_OpenFAbsImageColumnsReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsProofV1
