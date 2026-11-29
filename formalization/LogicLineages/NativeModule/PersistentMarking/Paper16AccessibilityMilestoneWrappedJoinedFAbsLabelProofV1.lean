module

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelReadProofV1

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsLabelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelObserverProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralPositiveBooleanProof
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalFirstHopCoreProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof

/-! Frozen targets SHA-256 `41ee9ebd95223ee6e6daeded5705563efc0b2c4b1ee85686a96990ea64277960`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsLabelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptance (constantZero conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionAccept)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (successorValue outputTransport valueUnique programRename)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply cancelSuc)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralEnrichedEdgeProof (D)
open NumberedWindowInternalLiteralPositiveBooleanProof (exact_OpenPositiveConjunction)
open NumberedWindowInternalOriginalFirstHopCoreProof (exact_OriginalLiteralAddressReport)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderReadProofV2 (atEndpointValue)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
  (Accepted atEndpoint compareValues either labelEarlier)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (numberedHeader ordinaryHeader finiteLabelValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsCompareIntroProofV2 (compareValueAccepted eitherAcceptRight)
open Paper16AccessibilityMilestoneWrappedJoinedLabelObserverTargetsV1 (numberedLabelStamp)
open Paper16AccessibilityMilestoneWrappedJoinedLabelObserverProofV1 (exact_NumberedLabelAtFilteredLeast)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsLabelTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

open Paper16AccessibilityMilestoneWrappedJoinedLabelReadProofV1 (exact_NumberedLabelStampReads)

private theorem stampFromRawFields (q label : OTerm α)
    (seen : D B Γ (unary (header 5 5) (suc z) q ⊓ unary (field 2) label q)) :
    D B Γ (unary numberedLabelStamp (suc label) q) := by
  obtain ⟨seen⟩ := seen
  have next := makeUnary .succ (field 2) (suc label) q label
    (successorValue ![label]) ⟨Derivation.conjunctionRight seen⟩
  exact successorBranchIntro (header 5 5) (constantZero 1) (applyUnary .succ (field 2)) (suc label) z
    ![q] ⟨Derivation.conjunctionLeft seen⟩ next

private theorem fieldsAtAddress (ctx ty raw label : OTerm α)
    (seen : D B Γ (unary (header 5 5) (suc z) raw ⊓ unary (field 2) label raw)) :
    D B Γ (unary numberedHeader (suc z) (addressTerm ctx ty raw)) ∧
      D B Γ (unary finiteLabelValue label (addressTerm ctx ty raw)) := by
  obtain ⟨seen⟩ := seen
  obtain ⟨reports⟩ := exact_OriginalLiteralAddressReport (B := B) (Γ := Γ) ctx ty raw
  let x := addressTerm ctx ty raw
  have value : D B Γ (unary rawLeast raw x) :=
    ⟨.conjunctionRight (.conjunctionRight (.conjunctionRight reports))⟩
  exact ⟨makeUnary (header 5 5) rawLeast (suc z) x raw ⟨.conjunctionLeft seen⟩ value,
    makeUnary (field 2) rawLeast label x raw ⟨.conjunctionRight seen⟩ value⟩

theorem exact_FAbsLabelComparisonAtLeast : FAbsLabelComparisonAtLeast := by
  intro s P base T V TV baseM B α Γ ctx srcTy dstTy q r src dst before after C Base L callQ callR fieldsQ fieldsR less
  let x := addressTerm ctx srcTy src
  let y := addressTerm ctx dstTy dst
  let test := compareValues ltTest finiteLabelValue
  let bothNumbered := conjunction (atEndpoint numberedHeader 1) test
  have srcStamp := exact_NumberedLabelAtFilteredLeast s P base T V TV baseM B α Γ
    ctx srcTy q src (suc before) callQ (stampFromRawFields q before fieldsQ)
  have dstStamp := exact_NumberedLabelAtFilteredLeast s P base T V TV baseM B α Γ
    ctx dstTy r dst (suc after) callR (stampFromRawFields r after fieldsR)
  obtain ⟨headerX,labelX⟩ := fieldsAtAddress ctx srcTy src before
    (exact_NumberedLabelStampReads B α Γ src before srcStamp)
  obtain ⟨headerY,labelY⟩ := fieldsAtAddress ctx dstTy dst after
    (exact_NumberedLabelStampReads B α Γ dst after dstStamp)
  have accepts : D B Γ (Accepted test y x) :=
    compareValueAccepted ltTest finiteLabelValue after before labelY labelX less
  have finite : D B Γ (Accepted bothNumbered y x) :=
    conjunctionAccept (atEndpoint numberedHeader 1) test ![y,x]
      (atEndpointValue numberedHeader 1 ![y,x] (suc z) headerX) accepts
  exact conjunctionAccept (atEndpoint numberedHeader 0) (either (atEndpoint ordinaryHeader 1) bothNumbered)
    ![y,x] (atEndpointValue numberedHeader 0 ![y,x] (suc z) headerY)
    (eitherAcceptRight (atEndpoint ordinaryHeader 1) bothNumbered finite)

#print axioms exact_FAbsLabelComparisonAtLeast

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsLabelProofV1
