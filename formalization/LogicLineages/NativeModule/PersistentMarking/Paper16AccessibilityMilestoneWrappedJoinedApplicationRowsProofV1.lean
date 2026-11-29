module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedApplicationCasesTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedAllAuxProofV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictDualChildProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralApplicationRowsProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictDualAddressedAllAuxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationFrontendOpenFormulaProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalNeutralFactsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityDownwardSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target SHA-256 0df200beb6c8e0962ba2b1237120a8c2f4b5c7264643651ac5f55be8d3a9242a. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedApplicationRowsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalComputabilityDownwardSyntaxProof (edgeRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparsePathSuccessfulAdvanceTargets (hopCalls)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalSparseApplicationFrontendOpenFormulaProof (inputsRename)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open NumberedWindowInternalSparsePackedDomainTargets (hasLeast)
open NumberedWindowInternalAtomicRefinement (bottomSource)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalNeutralFactsTargets (direct atom)
open NumberedWindowInternalNeutralFactsSyntaxProof (atomRename)
open NumberedWindowInternalLiteralFunctionGuardInversionProof (Parts)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof (fullAuxiliaryDecorator)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalLiteralCoveredMemoAuxRowProof (childAtWindow)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralAddressedChildReportsProof (S hop)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralAtomicLeastOpenProof (D)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralApplicationRowsProof (exact_OpenLiteralApplicationRows)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalLiteralAuxRootLeaf (functionLambdaHeader)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalLiteralStrictDualAddressedAllAuxProof (exact_OpenStrictDualAddressedAllAux)

attribute [local irreducible] programGraph
variable {α : Type} {Γ : List (Formula α)}

open Paper16AccessibilityMilestoneWrappedJoinedApplicationCasesTargetsV2 (OpenWrappedAllApplicationRows)
open Paper16AccessibilityMilestoneWrappedJoinedAllAuxProofV1 (exact_OpenWrappedAddressedAllAux)

theorem exact_OpenWrappedAllApplicationRows : OpenWrappedAllApplicationRows := by
  intro C X s leaf other rawBase base rawT V T i cv tv L₀ wrapped c α Γ x u t y goal
    W Z raw L R data B extension accepted step beta use
  let disj := atom bottomSource y ⊔ goal
  apply exact_OpenLiteralApplicationRows i L x u t disj accepted
  intro β j Δ ctx result dom cod fn arg k keep left right parsed least address
  change D B Δ ((atom bottomSource y).relabel j ⊔ goal.relabel j)
  rw [atomRename]
  have step' := renameInto step j Δ keep
  simp only [direct,edgeRename] at step'
  apply exact_OpenWrappedAddressedAllAux C X s leaf other rawBase base rawT V T i cv tv L₀ wrapped c β Δ
    (t.relabel j) (y.relabel j) ctx dom cod fn arg k (goal.relabel j)
    extension address least step'
  · intro γ m Ξ sc st before after cert q w r payload h traced ec et eb app witness rule head erased calls
    let n := m ∘ j
    have keepN (φ : Formula α) (used : φ ∈ Γ) : φ.relabel n ∈ Ξ := by
      simpa only [n,formulaRelabelComposition] using h _ (keep φ used)
    have l := renameInto left m Ξ h
    have r' := renameInto right m Ξ h
    simp only [unaryRename,sucRelabel,zRelabel,n,Term.relabel_relabel] at l r'
    have p := renameInto parsed m Ξ h
    simp only [inputsRename,n,Term.relabel_relabel] at p
    have finish := beta γ n Ξ (ctx.relabel m) (result.relabel m) (dom.relabel m) (cod.relabel m)
      (fn.relabel m) (arg.relabel m) (k.relabel m) sc st before after cert q w r payload
      keepN l r' p (by simpa only [n,Term.relabel_relabel] using traced)
      ec et eb app witness rule head calls
    simpa only [n,formulaRelabelComposition] using finish
  · intro γ m Ξ sc st before after cert q w r d e f a child d' e' g a' h traced ec et eb app parts fits strict erased calls
    let n := m ∘ j
    have keepN (φ : Formula α) (used : φ ∈ Γ) : φ.relabel n ∈ Ξ := by
      simpa only [n,formulaRelabelComposition] using h _ (keep φ used)
    have l := renameInto left m Ξ h
    have r' := renameInto right m Ξ h
    simp only [unaryRename,sucRelabel,zRelabel,n,Term.relabel_relabel] at l r'
    have p := renameInto parsed m Ξ h
    simp only [inputsRename,n,Term.relabel_relabel] at p
    have finish := use γ n Ξ (ctx.relabel m) (result.relabel m) (dom.relabel m) (cod.relabel m)
      (fn.relabel m) (arg.relabel m) (k.relabel m) sc st before after cert q w r d e f a child d' e' g a'
      keepN l r' p (by simpa only [n,Term.relabel_relabel] using traced)
      ec et eb app parts fits strict calls
    simpa only [n,formulaRelabelComposition] using finish

#print axioms exact_OpenWrappedAllApplicationRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedApplicationRowsProofV1
