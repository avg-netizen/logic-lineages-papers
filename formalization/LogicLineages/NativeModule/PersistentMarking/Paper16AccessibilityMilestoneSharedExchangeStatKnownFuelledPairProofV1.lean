module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatKnownFuelledPairTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPathFuelOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatKnownBoundedPairProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalSupportProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof

/-! Frozen target 13bb4a52. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatKnownFuelledPairProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (hopCodeTerm)
open Paper16AccessibilityMilestoneCommonTupleStatPathFuelOpenProofV1 (exact_OpenStatPathWithinOriginalFuel)
open Paper16AccessibilityMilestoneSharedExchangeStatKnownBoundedPairProofV1 (exact_OpenActualStatKnownBoundedPairPath)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalSupportProofV1 (hopRename)
open Paper16AccessibilityMilestoneSharedExchangeStatKnownFuelledPairTargetsV1

theorem exact_OpenActualStatKnownFuelledPair : OpenActualStatKnownFuelledPair := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i Qc
    leaf old middle path decl headers typeFit mark lower B α Γ ctx q r sourceTy targetTy cap W fuel binders leafA leafB goal
    wrapped bound rawQ rawR parsed source target left right terminal use
  apply exact_OpenActualStatKnownBoundedPairPath S K F Decl DA R TV HV fallback origin leaves Hraw decl headers typeFit mark lower
    B α Γ ctx q r sourceTy targetTy cap W binders leafA leafB goal wrapped rawQ rawR parsed source target left right terminal
  intro β j Δ a b count cert scan keep equal endpoints scalar chosen
  have observedW := renameInto wrapped j Δ keep
  have observedFuel := renameInto bound j Δ keep
  rw [unaryRename] at observedW observedFuel
  let cap' := cap.relabel j
  let w' := W.relabel j
  let H' := hopCodeTerm cap' cap' w' cap'
  have checked := exact_OpenStatPathWithinOriginalFuel B β Δ cap' w' (fuel.relabel j) count H' scan cert
    observedW observedFuel chosen.countBound ⟨equalToNext (refl H')⟩
    (by simpa only [hopRename,H',cap',w'] using chosen.scan) chosen.certBound
  exact use β j Δ a b cert keep equal endpoints scalar chosen.accepted checked

#print axioms exact_OpenActualStatKnownFuelledPair

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatKnownFuelledPairProofV1
