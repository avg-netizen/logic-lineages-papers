module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBetaExistsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnPairProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportAtomObservationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionGuardProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 `047cd12af2d5bd693f8a5b206d52113a81525471981ff1e6f9c4a022dba269f5`. -/

#eval IO.FS.writeFile "/tmp/lean-strict-beta-columns-stage.txt" "columns imports complete"

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (headTransport programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalLiteralSingletonLambdaOpenRowsProof (exact_OpenLambdaRead)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc z unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportAtomObservationProofV1 (exact_KnownBetaArgumentObservation)
open Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceProofV1 (exact_BetaObservationSwap)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1 (exact_OpenInstalledMatrixPositive)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneCommonTupleBetaExistsProofV1 (exact_OpenActualTypedBetaExists)
open Paper16AccessibilityMilestoneSharedExchangeBetaFunctionGuardProofV1 (exact_OpenPositiveLambdaBetaGuard)
open Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnPairTargetsV1 (TypedBetaImageExistsAt TypedBetaImageMatrixAt)
open Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnPairProofV1 (exact_OpenTypedBetaColumnPair)
open Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnsTargetsV1
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

attribute [local irreducible] programGraph

theorem exact_StrictPhysicalBetaObservation : StrictPhysicalBetaObservation := by
  intro U L B α Γ ctx dom cod arg f body image selected shape run
  have fields := exact_OpenLambdaRead (B := B) (Γ := Γ) dom body
  have head : D B Γ (programGraph (header 2 2) (suc z) ![f]) :=
    headTransport (header 2 2) (suc z) (lambdaTerm dom body) f Fin.elim0 (shape.map symm) fields.1
  have read : D B Γ (unary (field 1) body f) :=
    headTransport (field 1) body (lambdaTerm dom body) f Fin.elim0 (shape.map symm) fields.2.2
  have obs := (exact_BetaObservationSwap U L B α Γ f ctx dom cod arg (suc selected)).trans
    (exact_KnownBetaArgumentObservation U L B α Γ f ctx dom cod arg body image (suc selected) read run)
  have guard := exact_OpenPositiveLambdaBetaGuard U L B α Γ ctx dom cod arg f selected
  exact ⟨fun held => obs.mp (guard.mp held).2, fun least => guard.mpr ⟨head,obs.mpr least⟩⟩

#eval IO.FS.writeFile "/tmp/lean-strict-beta-columns-stage.txt" "columns observation proof complete"

set_option Elab.async false in
set_option maxHeartbeats 270000 in
theorem exact_OpenStrictTypedBetaColumns : OpenStrictTypedBetaColumns := by
  run_tac IO.FS.writeFile "/tmp/lean-strict-beta-columns-stage.txt" "columns before installed intro"
  intro S K F Decl DA R TV HV fallback s P V Va Q U M decl headers
  run_tac IO.FS.writeFile "/tmp/lean-strict-beta-columns-stage.txt" "columns installed parameters available"
  have existsImage : TypedBetaImageExistsAt Q U :=
    exact_OpenActualTypedBetaExists S K F Decl DA R TV HV fallback decl headers
  run_tac IO.FS.writeFile "/tmp/lean-strict-beta-columns-stage.txt" "columns installed existence available"
  have headersVa := exact_UnitAuxSyntaxHeaders V TV headers
  run_tac IO.FS.writeFile "/tmp/lean-strict-beta-columns-stage.txt" "columns syntax header available"
  have matrixAt : TypedBetaImageMatrixAt U M := by
    intro B α Γ input raw image held
    run_tac IO.FS.writeFile "/tmp/lean-strict-beta-columns-stage.txt" "columns matrix projection parameters available"
    exact exact_OpenInstalledMatrixPositive Va (matrixShiftHit Va) headersVa B α Γ input raw image held
  run_tac IO.FS.writeFile "/tmp/lean-strict-beta-columns-stage.txt" "columns matrix projection available"
  intro B α Γ ctx dom cod arg a b goal argQ aQ bQ use
  run_tac IO.FS.writeFile "/tmp/lean-strict-beta-columns-stage.txt" "columns actual pointwise parameters available"
  apply exact_OpenTypedBetaColumnPair Q U M existsImage matrixAt B α Γ ctx dom cod arg a b goal argQ aQ bQ
  run_tac IO.FS.writeFile "/tmp/lean-strict-beta-columns-stage.txt" "columns actual pointwise application available"
  intro β j Δ left right keep leftQ rightQ leftRun rightRun leftCol rightCol
  exact use β j Δ left right keep leftQ rightQ leftRun rightRun leftCol rightCol

#eval IO.FS.writeFile "/tmp/lean-strict-beta-columns-stage.txt" "columns installed closure complete"

#print axioms exact_StrictPhysicalBetaObservation
#print axioms exact_OpenStrictTypedBetaColumns

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnsProofV1
