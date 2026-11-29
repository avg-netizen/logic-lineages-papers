module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSelectedTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEnrichedCanonicalChildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnCoverageProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictMeasuredPlainLiftProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target SHA-256 da3e57644d8044c64dfe69e7d94200fc0084041a5050c421f7b8bd40d2008528. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSelectedProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc zRelabel sucRelabel)
open NumberedWindowInternalLiteralEnrichedCanonicalChildProof (exact_OpenEnrichedCanonicalChild)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralLeastOnCoverageProof (exact_OpenLeastOnFromCoverage)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (casesLeastOn)
open NumberedWindowInternalLiteralSealedWindowProof (exact_OpenSealedWindow)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalStrictAuxWindowTargets (strictAuxWindow)
open Paper16AccessibilityMilestoneWrappedJoinedStatSelectedTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenStatSelectedEndpoint : OpenStatSelectedEndpoint := by
  intro s base T V tv M cv Base finite C E Q L i ends stable selected B α Γ ctx ty q goal
    validCtx validTy finiteTy source use
  have strict := ((exact_OpenJoinedAuxiliaryWindow s base T V tv M ctx ty q).mp source).1
  have covered := ((exact_OpenSealedWindow C s (strictAuxWindow base T) ctx ty q).1 strict).2
  apply casesLeastOn C E s ctx ty q goal (exact_OpenLeastOnFromCoverage C E s ctx ty q covered)
  intro β j Δ k keep physical
  have ctxReport := renameInto validCtx j Δ keep
  have tyReport := renameInto validTy j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at ctxReport tyReport
  have listed := renameInto finiteTy j Δ keep
  simp only [literalMembership,graphRename,numeralRename] at listed
  have inWindow := renameInto source j Δ keep
  rw [windowRename] at inWindow
  have scalar := exact_OpenEnrichedCanonicalChild cv tv C Q E s finite
    (ctx.relabel j) (ty.relabel j) (q.relabel j) k ends stable ctxReport tyReport listed inWindow physical
  exact use β j Δ k keep
    (selected B β Δ (ctx.relabel j) (ty.relabel j) (q.relabel j) k physical) scalar

#print axioms exact_OpenStatSelectedEndpoint

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSelectedProofV1
