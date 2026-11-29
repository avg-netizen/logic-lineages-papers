module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelReadTargetsV1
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

/-! Frozen targets SHA-256 `a91050039e21fedab31fbdbb368c101ce5fe681314acd1e45295265b01292ce6`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelReadProofV1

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
open Paper16AccessibilityMilestoneWrappedJoinedLabelReadTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_NumberedLabelStampReads : NumberedLabelStampReads := by
  intro B α Γ q label held
  let H := header 5 5
  let value := applyUnary .succ (field 2)
  let goal := unary H (suc z) q ⊓ unary (field 2) label q
  apply optionGraphCases H ![q] goal
  · intro β j Δ keep rejected
    rw [inputsRename] at rejected
    have moved := renameInto held j Δ keep
    simp only [unaryRename,sucRelabel] at moved
    have unavailable := zeroBranchElim H (constantZero 1) value (suc (label.relabel j))
      ![q.relabel j] rejected moved
    obtain ⟨bad⟩ := valueUnique (constantZero 1) (suc (label.relabel j)) z ![q.relabel j]
      unavailable (constantZeroValue ![q.relabel j])
    exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩
  · intro β j Δ event keep checked
    rw [inputsRename] at checked
    have moved := renameInto held j Δ keep
    simp only [unaryRename,sucRelabel] at moved
    let raw := q.relabel j
    let l := label.relabel j
    have stamp := successorBranchElim H (constantZero 1) value (suc l) event ![raw] checked moved
    have numbered : D B Δ (unary H (suc z) raw) := by
      change D B Δ (unary (header 5 5) (suc event) raw) at checked
      change D B Δ (unary (header 5 5) (suc z) raw)
      unfold unary header nodeGood at checked ⊢
      exact exact_OpenPositiveConjunction _ _ ![raw] event checked
    simp only [goal,conjunctionRename,unaryRename,sucRelabel,zRelabel]
    apply programCases (field 2) ![raw] _
    intro γ k Θ observed stay read
    rw [inputsRename] at read
    simp only [conjunctionRename,unaryRename,sucRelabel,zRelabel]
    have wanted := renameInto stamp k Θ stay
    simp only [programRename,inputsRename,sucRelabel] at wanted
    have headerReport := renameInto numbered k Θ stay
    simp only [unaryRename,sucRelabel,zRelabel] at headerReport
    have calculated := makeUnary .succ (field 2) (suc observed) (raw.relabel k) observed
      (successorValue ![observed]) read
    have same := valueUnique value (suc observed) (suc (l.relabel k)) ![raw.relabel k] calculated wanted
    obtain ⟨known⟩ := outputTransport (field 2) observed (l.relabel k) ![raw.relabel k]
      (same.map cancelSuc) read
    obtain ⟨headerProof⟩ := headerReport
    exact ⟨Derivation.conjunctionIntroduction headerProof known⟩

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

theorem exact_NumberedLabelComparisonAtFilteredLeast : NumberedLabelComparisonAtFilteredLeast := by
  intro s P base T V TV baseM B α Γ ctx ty q r src dst before after C Base L callQ callR fieldsQ fieldsR less
  let x := addressTerm ctx ty src
  let y := addressTerm ctx ty dst
  let test := compareValues ltTest finiteLabelValue
  let bothNumbered := conjunction (atEndpoint numberedHeader 1) test
  have srcStamp := exact_NumberedLabelAtFilteredLeast s P base T V TV baseM B α Γ
    ctx ty q src (suc before) callQ (stampFromRawFields q before fieldsQ)
  have dstStamp := exact_NumberedLabelAtFilteredLeast s P base T V TV baseM B α Γ
    ctx ty r dst (suc after) callR (stampFromRawFields r after fieldsR)
  obtain ⟨headerX,labelX⟩ := fieldsAtAddress ctx ty src before
    (exact_NumberedLabelStampReads B α Γ src before srcStamp)
  obtain ⟨headerY,labelY⟩ := fieldsAtAddress ctx ty dst after
    (exact_NumberedLabelStampReads B α Γ dst after dstStamp)
  have accepts : D B Γ (Accepted test y x) :=
    compareValueAccepted ltTest finiteLabelValue after before labelY labelX less
  have finite : D B Γ (Accepted bothNumbered y x) :=
    conjunctionAccept (atEndpoint numberedHeader 1) test ![y,x]
      (atEndpointValue numberedHeader 1 ![y,x] (suc z) headerX) accepts
  exact conjunctionAccept (atEndpoint numberedHeader 0) (either (atEndpoint ordinaryHeader 1) bothNumbered)
    ![y,x] (atEndpointValue numberedHeader 0 ![y,x] (suc z) headerY)
    (eitherAcceptRight (atEndpoint ordinaryHeader 1) bothNumbered finite)

#print axioms exact_NumberedLabelStampReads
#print axioms exact_NumberedLabelComparisonAtFilteredLeast

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelReadProofV1
