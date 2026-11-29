module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairProjectionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankMemoProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankProjectionProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (pairOf)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue unaryRecover)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename quadInputsRename)
open NumberedWindowInternalSparseFieldParser (scratchTable scratchRow)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionTargetsV1 (selectedRawRow)
open Paper16AccessibilityMilestoneStructuralStackRawRankMemoProofV1 (exact_RawRankStep)
open Paper16AccessibilityMilestoneStructuralStackRawRankProjectionProofV1 (exact_RawRankSelectedRow)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1 (after)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairProjectionProofV1 (exact_NativePairProjection)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 560000 in
theorem exact_LexicalRankProjection : LexicalRankProjection := by
  intro term Base L R B α Γ prior old value step table
  let selected := selectedRawRow Base step
  let col := lexicalColumn term
  let left := unary (after col selected) value (suc prior)
  let right := programGraph (lexicalColumnStage term L R) value ![prior,old,z,z]
  have casesAtRow (goal : Formula α)
      (carry : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (row : OTerm β),
        (∀ p ∈ Γ, p.relabel j ∈ Δ) →
        D B Δ (unary selected row (suc (prior.relabel j))) →
        D B Δ (programGraph step row ![prior.relabel j,old.relabel j,z,z]) →
        D B Δ (goal.relabel j)) : D B Γ goal := by
    apply programCases (scratchRow Base step) ![suc prior,z,z] goal
    intro β j Δ row keep actual
    simp only [tripleInputsRename,sucRelabel,zRelabel] at actual
    have saved := renameInto table j Δ keep
    simp only [programRename,tripleInputsRename,zRelabel] at saved
    have exactSelected := (exact_RawRankSelectedRow Base step B β Δ
      (suc (prior.relabel j)) row).mpr actual
    have exactStage := (exact_RawRankStep Base step B β Δ (prior.relabel j)
      (old.relabel j) row saved).mpr actual
    exact carry β j Δ row keep exactSelected exactStage
  constructor
  · intro observed
    apply casesAtRow right
    intro β j Δ row keep seen computed
    have graph := renameInto observed j Δ keep
    simp only [left,unaryRename,sucRelabel] at graph
    let xs : Fin 4 → OTerm β := ![prior.relabel j,old.relabel j,z,z]
    have p := unaryRecover col selected (value.relabel j) row ![suc (prior.relabel j)] graph seen
    have full : D B Δ (programGraph (after col step) (value.relabel j) xs) :=
      unaryValue col step (value.relabel j) row xs p computed
    simpa only [right,programRename,quadInputsRename,zRelabel] using
      (exact_NativePairProjection term 4 L R B β Δ xs (value.relabel j)).mp full
  · intro observed
    apply casesAtRow left
    intro β j Δ row keep seen computed
    have graph := renameInto observed j Δ keep
    simp only [right,programRename,quadInputsRename,zRelabel] at graph
    let xs : Fin 4 → OTerm β := ![prior.relabel j,old.relabel j,z,z]
    have full := (exact_NativePairProjection term 4 L R B β Δ xs (value.relabel j)).mpr graph
    have p := unaryRecover col step (value.relabel j) row xs full computed
    simp only [left,unaryRename,sucRelabel]
    exact unaryValue col selected (value.relabel j) row ![suc (prior.relabel j)] p seen

#print axioms exact_LexicalRankProjection

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankProjectionProofV1
