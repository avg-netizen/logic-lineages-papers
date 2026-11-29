module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixAtomsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAtomicRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsNilProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixAtomsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1
  (exact_OpenLexicalEmptyRequirementContext exact_OpenLexicalMatrixResultTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAtomicRowsProofV1
  (exact_OpenLexicalRetainedAtomRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsNilProofV1 (exact_OpenLexicalNilColumns)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsProofV1 (exact_MatrixRetainedAtoms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsProofV1 (exact_MatrixEmptyArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixAtomsTargetsV1

theorem exact_OpenLexicalMatrixAtoms : OpenLexicalMatrixAtoms := by
  intro s F Decl DA R TV HV G B α Γ input depth src dst parsed out
  dsimp only
  intro destination
  let P := typedTermPrograms s F Decl DA R TV HV
  let A := typedArgsPrograms s F Decl DA R TV HV
  let Ann := annType F Decl
  let AnnArgs := annArgs F Decl
  refine ⟨?_,?_,?_⟩
  · intro ty index source observed
    have rows := exact_MatrixRetainedAtoms G B α Γ input depth ty
    have empty := (exact_OpenLexicalRetainedAtomRequirements R Ann AnnArgs DA B α Γ ty index).1
    exact exact_OpenLexicalMatrixResultTransport P G true B α Γ (namedTerm 0 ty index) input depth
      dst ty (namedTerm 0 ty index) out (rows.1 index) observed
      (exact_OpenLexicalEmptyRequirementContext P B α Γ src dst _ ty parsed source empty destination)
  · intro ty source observed
    have rows := exact_MatrixRetainedAtoms G B α Γ input depth ty
    have empty := (exact_OpenLexicalRetainedAtomRequirements R Ann AnnArgs DA B α Γ ty z).2
    exact exact_OpenLexicalMatrixResultTransport P G true B α Γ (typeLeafTerm ty) input depth
      dst ty (typeLeafTerm ty) out rows.2 observed
      (exact_OpenLexicalEmptyRequirementContext P B α Γ src dst _ ty parsed source empty destination)
  · intro tys source observed
    have empty := (exact_OpenLexicalNilColumns R Ann AnnArgs DA B α Γ).2
    exact exact_OpenLexicalMatrixResultTransport A G false B α Γ z input depth dst tys z out
      (exact_MatrixEmptyArgumentValue G B α Γ input depth) observed
      (exact_OpenLexicalEmptyRequirementContext A B α Γ src dst z tys parsed source empty destination)

#print axioms exact_OpenLexicalMatrixAtoms

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixAtomsProofV1
