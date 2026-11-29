module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentReplayProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesLexicalCoverageProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralCoveredMemoObservationsProof (exact_OpenCoveredMemoObservations)
open Paper16AccessibilityMilestoneStructuralStackCoherentReplayProofV2 (exact_CoherentWindowReplay)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerProofV1 (exact_OpenLexicalFormerReplayRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesLexicalCoverageProofV2
  (exact_LexicalMeasuredNonAuxCoverage)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsTargetsV1

theorem exact_OpenLexicalMeasuredRawReports : OpenLexicalMeasuredRawReports := by
  intro s inside F Decl DA R TV HV fallback decl B α Γ ctx ty raw P M V Va C T base source
  have rows := exact_OpenLexicalFormerReplayRows s inside F Decl DA R TV HV M decl
    (exact_LexicalMeasuredNonAuxCoverage s inside F Decl DA R TV HV fallback)
  have whole := exact_CoherentWindowReplay s inside F Decl DA R TV HV M
    (lexicalFormer s F Decl DA R TV HV) rows B α Γ ctx ty raw source
  obtain ⟨strict,covered⟩ := (exact_OpenJoinedAuxiliaryWindow s base T V TV M ctx ty raw).mp whole
  obtain ⟨observations⟩ := exact_OpenCoveredMemoObservations C s base T Va ctx ty raw covered
  exact ⟨whole,covered,strict,⟨Derivation.conjunctionRight observations⟩⟩

#print axioms exact_OpenLexicalMeasuredRawReports
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalRawReportsProofV1
