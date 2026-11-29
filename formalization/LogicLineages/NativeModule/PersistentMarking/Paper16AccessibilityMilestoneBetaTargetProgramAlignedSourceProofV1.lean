module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramAlignedSourceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSharedPoolProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCoveredMemoObservationsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramAlignedSourceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport valueUnique)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseApplicationOutputCoreReportSyntaxProof (auxiliaryRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (typesTerm)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredPlainLiftProof (ParentTypeEvidence)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
  (exact_OpenJoinedAuxiliaryWindow exact_OpenJoinedAuxiliaryParent)
open NumberedWindowInternalLiteralCoveredMemoObservationsProof (exact_OpenCoveredMemoObservations)
open NumberedWindowInternalLiteralStrictImageRetapeProof (exact_OpenStrictChildPrimitiveReport)
open NumberedWindowInternalLiteralPackedLeastOnProof (leastOnGraph)
open NumberedWindowInternalLiteralLeastOnCoverageProof (exact_OpenLeastOnFromCoverage)
open NumberedWindowInternalLiteralLeastOnMembersProof (leastOnRename)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (casesLeastOn)
open NumberedWindowInternalLiteralBiAuxImageTransportProof (exact_OpenBiAuxCanonicalImage)
open NumberedWindowInternalLiteralBiAuxWindowLiftProof (exact_OpenJoinedWindowAssembly)
open Paper16AccessibilityMilestoneBetaTargetProgramSharedPoolProofV1 (exact_SeedWindowFromSelected)
open Paper16AccessibilityMilestoneBetaTargetProgramAlignedSourceTargetsV1

attribute [local irreducible] programGraph

private theorem renameTypes {B : Positive (Fin 1)} {α β : Type}
    {Γ : List (Formula α)} {Δ : List (Formula β)}
    (s : Settings) (T TV : Program 1) (dom cod : OTerm α) (j : α → β)
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (types : ParentTypeEvidence s T TV B Γ dom cod) :
    ParentTypeEvidence s T TV B Δ (dom.relabel j) (cod.relabel j) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [conjunctionRename,unaryRename,sucRelabel,zRelabel] using renameInto types.typed j Δ keep
  · simpa only [conjunctionRename,unaryRename,sucRelabel,zRelabel] using renameInto types.wellFormed j Δ keep
  · simpa only [graphRename,typesTerm,numeralRename] using renameInto types.domain j Δ keep
  · simpa only [graphRename,typesTerm,numeralRename] using renameInto types.codomain j Δ keep

set_option maxHeartbeats 600000 in
theorem exact_AlignedSourceReports : AlignedSourceReports := by
  intro s X base T V TV baseM B α Γ ctx dom cod f a fn arg chosen C Q Base E L₀ q
    reverse windows stable checked types fnWindow argWindow fnClass argClass selected
  have fLeast : D B Γ (leastOnGraph C E s ctx (rawCons dom cod) f fn) :=
    exact_OpenStrictChildPrimitiveReport L₀ ctx (rawCons dom cod) f fn fnClass
  have aLeast : D B Γ (leastOnGraph C E s ctx dom a arg) :=
    exact_OpenStrictChildPrimitiveReport L₀ ctx dom a arg argClass
  have fWindow := exact_SeedWindowFromSelected C E s Q windows B α Γ ctx (rawCons dom cod) f fn fLeast fnWindow
  have aWindow := exact_SeedWindowFromSelected C E s Q windows B α Γ ctx dom a arg aLeast argWindow
  obtain ⟨qWindow,qSyntax⟩ := exact_OpenJoinedAuxiliaryParent s base T V TV baseM ctx dom cod f a types fWindow aWindow
  refine ⟨qWindow,qSyntax,?_⟩
  have memo := ((exact_OpenJoinedAuxiliaryWindow s base T V TV baseM ctx cod q).1 qWindow).2
  obtain ⟨obs⟩ := exact_OpenCoveredMemoObservations C s base T (unitAuxSyntax V TV) ctx cod q memo
  have existsQ := exact_OpenLeastOnFromCoverage C E s ctx cod q ⟨Derivation.conjunctionLeft obs⟩
  apply casesLeastOn C E s ctx cod q _ existsQ
  intro β j Δ m keep rawLeast
  simp only [programRename,tripleInputsRename,sucRelabel,auxiliaryRename,q]
  let c := ctx.relabel j
  let d := dom.relabel j
  let k := cod.relabel j
  let f' := f.relabel j
  let a' := a.relabel j
  let g := fn.relabel j
  let b := arg.relabel j
  have fReady := renameInto fWindow j Δ keep
  have aReady := renameInto aWindow j Δ keep
  change D B Δ ((windowAt Q ctx (rawCons dom cod) f).relabel j) at fReady
  change D B Δ ((windowAt Q ctx dom a).relabel j) at aReady
  rw [windowRename,rawConsRename] at fReady
  rw [windowRename] at aReady
  have fCall := renameInto fLeast j Δ keep
  rw [leastOnRename,rawConsRename] at fCall
  have aCall := renameInto aLeast j Δ keep
  rw [leastOnRename] at aCall
  have src := rawLeast
  simp only [q,auxiliaryRename] at src
  have parent := exact_OpenBiAuxCanonicalImage s X T V TV baseM Q
    (exact_OpenJoinedWindowAssembly s base T V TV baseM) c d k f' a' g b m
    reverse windows stable (renameTypes s T TV dom cod j keep types) fReady aReady fCall aCall src
  have expected := renameInto selected j Δ keep
  rw [leastOnRename,auxiliaryRename] at expected
  let canonical := auxiliaryTerm d k g b
  have eq := valueUnique L₀ (suc m) (suc (chosen.relabel j)) ![c,k,canonical] parent expected
  let original := auxiliaryTerm d k f' a'
  exact outputTransport _ (suc m) (suc (chosen.relabel j)) ![c,k,original] eq
    (checked B β Δ c k original m src)

#print axioms exact_AlignedSourceReports

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramAlignedSourceProofV1

