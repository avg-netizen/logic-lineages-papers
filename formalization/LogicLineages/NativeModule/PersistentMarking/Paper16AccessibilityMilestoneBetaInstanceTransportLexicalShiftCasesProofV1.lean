module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl cancelSuc)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary suc z)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (structuralSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1 (exact_LexicalInstanceHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1 (exact_OpenInstalledMatrixShiftReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1 (exact_MatrixTermReportCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftProofV1 (exact_OpenUnitZeroShift)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound matrixShiftValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftCasesTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenLexicalShiftCases : OpenLexicalShiftCases := by
  intro F Decl TV HV B α Γ arg amount goal valid use
  apply exact_MatrixTermReportCases matrixShiftBound B α Γ amount z arg goal
  intro β j Δ _ image keep _ _ matrix
  have validJ := renameInto valid j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at validJ
  have shifted := (exact_OpenInstalledMatrixShiftReport (lexicalInstanceSyntax F Decl TV HV)
    (exact_LexicalInstanceHeaders F Decl TV HV) B β Δ (arg.relabel j) (amount.relabel j) (suc image) validJ).mpr
    (by simpa only [matrixShiftValue,zRelabel] using matrix)
  exact use β j Δ image keep shifted

theorem exact_OpenLexicalShiftNeutralAtZero : OpenLexicalShiftNeutralAtZero := by
  intro F Decl TV HV B α Γ arg amount image valid shift
  let O := eqn amount z
  let Δ := O :: Γ
  let H := lexicalInstanceShift F Decl TV HV
  have zero : NumberedWindowInternalLiteralRootDispatchOpenProof.D B Δ O :=
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  have old := inputsTransport H (suc image) ![arg,amount] ![arg,z]
    (fun i => Fin.cases ⟨refl arg⟩ (Fin.cases zero (fun k => Fin.elim0 k)) i) (withHyp shift O)
  have unchanged := exact_OpenUnitZeroShift (structuralSyntax (annType F Decl) TV HV) TV B α Δ arg (withHyp valid O)
  have same := (valueUnique H (suc arg) (suc image) ![arg,z] unchanged old).map cancelSuc
  exact same.map Derivation.implicationIntroduction

#print axioms exact_OpenLexicalShiftCases
#print axioms exact_OpenLexicalShiftNeutralAtZero

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftCasesProofV1
