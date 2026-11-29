module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMeasureNumericTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeCalibrationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAtomsNumericProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxRawMemoCalibrationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeafMeasureNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalChosenAuxMeasureCombineNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxMeasureStepChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFactoredCoverChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

/-! Numeric agreement uses the source bounds theorem and the installed recursive
programs. Frozen target SHA-256 `35e7725c6d41ae88159fa6c09c100e883daed999946fdfa180a8572cf05786d8`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMeasureNumericProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof (vectorTwo)
open NumberedWindowExchangeAlgorithm (bits)
open NumberedWindowInternalAuxMeasureStepChecks (exact_PhysicalAuxMeasure)
open NumberedWindowInternalChosenAuxMeasureCombine (chosenCombine)
open NumberedWindowInternalChosenAuxMeasureCombineNumericProof (exact_ChosenAuxMeasureCombine)
open NumberedWindowInternalCoverNamedLeafMeasureNumericProof (exact_CoverNamedLeafMeasureBase)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalFactoredCoverChecks (exact_MeasureExchangeInvariance exact_SelectedFactoredCover)
open NumberedWindowInternalFactoredCoverTargets (TermMeasureCalibrated)
open NumberedWindowInternalLiteralBiAuxRawMemoCalibrationProof (exact_LiteralBiAuxRawMemo)
open NumberedWindowInternalSparseScalarEdge (exchangeTape)
open NumberedWindowInternalSparseScalarEdgeTargets (ActualTermExchange)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureNumericProofV1 (exact_ConstructorMeasureColumns)
open Paper16AccessibilityMilestoneStructuralStackExchangeAtomsNumericProofV1 (exact_LiteralExchangeHeadFit)
open Paper16AccessibilityMilestoneStructuralStackExchangeCalibrationProofV1 (exact_ExchangeColumnsFit)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeMeasureNumericTargetsV3

theorem exact_ActualStructuralMeasureFit : ActualStructuralMeasureFit := by
  intro fallback fit
  let M := actualTermMeasure fallback
  have columns : TermMeasureCalibrated M := (exact_ConstructorMeasureColumns fallback fit).1
  exact exact_PhysicalAuxMeasure (namedMeasureBase M) chosenCombine
    (exact_CoverNamedLeafMeasureBase M columns) exact_ChosenAuxMeasureCombine

theorem exact_ActualStructuralRawMeasureInvariance : ActualStructuralRawMeasureInvariance := by
  intro s Decl V Va fallback decl sourceSyntax auxSyntax fallbackFit a b X M raw
  let H := literalHeadExchange s.equivalentHeads
  have columnFit : ActualTermExchange s X := by
    intro x y
    have left : exchangeTape x y 0 = x := rfl
    have right : exchangeTape x y 1 = y := rfl
    rw [vectorTwo,left,right]
    exact exact_ExchangeColumnsFit H Decl s true V
      (exact_LiteralExchangeHeadFit s.equivalentHeads) decl sourceSyntax x y
  have rawFit := exact_LiteralBiAuxRawMemo s X Va columnFit auxSyntax a b
  have yes : (bits s.equivalentHeads a b).1 = true := by
    have bit := rawFit.symm.trans raw
    cases h : (bits s.equivalentHeads a b).1 <;> simp_all
  exact exact_MeasureExchangeInvariance M
    (exact_ActualStructuralMeasureFit fallback fallbackFit) s.equivalentHeads a b yes

/-- A source-calibrated fallback is available independently of exchange,
measurement transport, or least-representative selection. -/
theorem exact_StructuralMeasureFallback :
    ∃ fallback : Program 1, TermMeasureCalibrated fallback ∧
      TermMeasureCalibrated (chosenMeasure (namedMeasureBase (actualTermMeasure fallback))) := by
  obtain ⟨_,fallback,_,_,fit,_,_⟩ := exact_SelectedFactoredCover
  exact ⟨fallback,fit,exact_ActualStructuralMeasureFit fallback fit⟩

#print axioms exact_ActualStructuralMeasureFit
#print axioms exact_ActualStructuralRawMeasureInvariance
#print axioms exact_StructuralMeasureFallback

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMeasureNumericProofV1
