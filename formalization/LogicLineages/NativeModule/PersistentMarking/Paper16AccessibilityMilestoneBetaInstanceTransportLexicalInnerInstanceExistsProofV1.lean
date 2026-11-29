module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalInnerInstanceExistsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundDispatchProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixInnerProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverRefinedValidityCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalInnerInstanceExistsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open NumberedWindowInternalCoverSelectedValidityTargets (layout)
open NumberedWindowInternalCoverRefinedValidityCasesProof (exact_OpenCoverOriginalHeaderCases)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename packedBody)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1 (lexicalInstanceShift)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1 (exact_LexicalInstanceHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundDispatchProofV1 (exact_OpenLexicalBoundDispatch)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixFallbackAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixOpenProofV1 (exact_OpenMatrixSeedValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixInnerProofV1 (matrixRetapeThird)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1 (exact_MatrixTermReportCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalInnerInstanceExistsTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 920000 in
theorem exact_OpenLexicalInnerInstanceExists : OpenLexicalInnerInstanceExists := by
  intro F Decl TV HV B α Γ arg depth raw goal V inserted source use
  let H := lexicalInstanceShift F Decl TV HV
  let U := matrixFallbackAt V (matrixShiftHit V)
  let I := lexicalInnerInstance F Decl TV HV
  have headers := exact_LexicalInstanceHeaders F Decl TV HV
  apply exact_OpenCoverOriginalHeaderCases V layout B α Γ raw goal source (headers B α Γ raw source)
  intro tag arity listed β j Δ fields keep length _ same _ seen
  let a := arg.relabel j
  let d := depth.relabel j
  let q := raw.relabel j
  let shape := rawCons (numeral tag) (packedBody fields)
  have argOK := renameInto inserted j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at argOK
  have shapeOK : D B Δ (unary V (suc z) shape) := by
    apply inputsTransport V (suc z) ![q] ![shape] _ seen
    intro i
    obtain rfl := Fin.eq_zero i
    exact same
  apply exact_OpenLexicalBoundDispatch F Decl TV HV U B β Δ tag arity fields a d (goal.relabel j)
    listed length argOK shapeOK
  · intro _ _ _ finish
    apply exact_MatrixTermReportCases (boundInstance H) B β Δ a d shape (goal.relabel j)
    intro γ k Ξ _ image keep' _ _ computed
    have arg' := renameInto argOK k Ξ keep'
    have node' := renameInto shapeOK k Ξ keep'
    simp only [unaryRename,sucRelabel,zRelabel] at arg' node'
    have active := (exact_OpenMatrixSeedValue V H B γ Ξ (a.relabel k) (d.relabel k) (shape.relabel k)
      (suc image) arg' node').mpr computed
    exact finish γ k Ξ image keep' active
  · intro γ k Ξ image keep' actual
    let m := k ∘ j
    have shapeEq := renameInto same k Ξ keep'
    simp only [ID1Completion.InternalTagArithmeticSyntaxProof.eqnRelabel] at shapeEq
    have restored := matrixRetapeThird I (suc image) (a.relabel k) (d.relabel k)
      (shape.relabel k) (q.relabel k) (shapeEq.map symm) actual
    have retain : ∀ f ∈ Γ, f.relabel m ∈ Ξ := by
      intro f mem
      exact (formulaRelabelComposition j k f) ▸ keep' (f.relabel j) (keep f mem)
    rw [formulaRelabelComposition]
    exact use γ m Ξ image retain (by simpa only [a,d,q,Term.relabel_relabel] using restored)

#print axioms exact_OpenLexicalInnerInstanceExists

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalInnerInstanceExistsProofV1
