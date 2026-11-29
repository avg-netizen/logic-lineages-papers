module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFormedFreeTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreeWindowProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralOpenMatchedReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Free-variable replay at any actual formed typed context.
Frozen target SHA-256 `e2d31bde11fbc231f71a77b390c91361c6eb24a0fbaedc49ac7e2ca3fffda939`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFormedFreeProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalLiteralOpenMatchedReportProof (membershipRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationTargetsV2 (lambdaFormationBase)
open Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1 (formedResultBase)
open Paper16AccessibilityMilestoneBetaTargetProgramFreeWindowProofV2 (exact_FreeWindowAtParsedContext)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (atomTypeFront)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)
open Paper16AccessibilityMilestoneStructuralStackTypedContextCasesProofV1 (exact_TypedContextGuardCases)
open Paper16AccessibilityMilestoneStructuralStackFormedFreeTargetsV2

attribute [local irreducible] programGraph

theorem exact_FormedFreeDestination : FormedFreeDestination := by
  intro s seed T TV V₀ M₀ B α Γ dst ty index V Q context grammar typed member
  let earlier := boundFrontWindow T (lambdaClipWindow (atomTypeFront (lambdaFormationBase s seed T)))
  let goal := windowAt Q dst ty (namedTerm 0 ty index)
  apply exact_TypedContextGuardCases TV B α Γ dst goal context
  intro β j Δ parsed keep read _
  have typeHere := renameInto (show Nonempty (Derivation B Γ (unary TV (suc z) ty)) from typed) j Δ keep
  have applies := renameInto (show Nonempty (Derivation B Γ (unary T (suc z) ty)) from grammar) j Δ keep
  have inList := renameInto member j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at typeHere applies
  rw [membershipRename] at inList
  simp only [goal,windowRename,namedRename]
  exact exact_FreeWindowAtParsedContext s earlier T TV (selectedValidity (boundSyntax TV V₀)) M₀ B β Δ
    (dst.relabel j) (ty.relabel j) (index.relabel j) parsed read applies typeHere inList

#print axioms exact_FormedFreeDestination

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFormedFreeProofV2
