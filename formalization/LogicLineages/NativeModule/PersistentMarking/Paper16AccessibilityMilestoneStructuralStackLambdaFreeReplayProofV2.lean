module

import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLambdaFreeReplayTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreeWindowProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSelectedContextProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeafGrammarWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedResultWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralOpenMatchedReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof

/-! The free body has the original stored type on the same Q. Frozen target
SHA-256 `7bebec6fa5539efd8e12617505bfdc6487d8bfa72db444ec7749b68f7cc96d26`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLambdaFreeReplayProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (trans)
open NumberedWindowInternalCoverHeadWindowTargets (grammarHeadBase)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverLambdaLexicalWindowTargets (lambdaLexicalBase)
open NumberedWindowInternalCoverLexicalBoundWindowTargets (lexicalBoundBase)
open NumberedWindowInternalCoverNamedLeafGrammarWindowProof (exact_OpenCoverNamedLeafGrammarWindowK)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverNamedResultTargets (namedResultBase)
open NumberedWindowInternalCoverNamedResultWindowProof (exact_OpenCoverNamedResultWindow)
open NumberedWindowInternalCoverNumberedTypeWindowTargets (numberedTypeBase)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralOpenMatchedReportProof (membershipRename)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSettingsGrammarGuardDefinitions (refitGuard)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell cellEquation)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open Paper16AccessibilityMilestoneBetaTargetProgramFreeWindowProofV2 (exact_FreeWindowAtParsedContext)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalOpenProofV1 (exact_LexicalResultLambdaChild)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalTargetsV2 (lexicalResultBase)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow)
open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxTargetsV1 (boundSyntax)
open Paper16AccessibilityMilestoneStructuralStackLambdaFreeReplayTargetsV2
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneStructuralStackSelectedContextProofV2 (exact_SelectedWindowContextExtension)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (atomTypeFront)

attribute [local irreducible] programGraph

theorem exact_FreeLambdaReplay : FreeLambdaReplay := by
  intro s seed T TV V₀ M W codes guards B α Γ ctx bind typ i result V Q raw parent
  let goal := windowAt Q (rawCons bind ctx) typ raw ⊓ eqn result (rawCons bind typ)
  let base := lexicalResultBase s seed T
  let inner := boundFrontWindow T (lambdaClipWindow (atomTypeFront (lambdaLexicalBase s seed T)))
  have objective : Nonempty (Derivation B Γ goal) := by
    apply exact_LexicalResultLambdaChild s seed T V TV (namedMeasureBase M) B α Γ
      ctx bind raw result goal parent
    intro β j Δ cod keep earlier
    let binder := bind.relabel j
    let c := ctx.relabel j
    let τ := typ.relabel j
    let index := i.relabel j
    let bodyCtx := rawCons binder c
    let seedBase := grammarHeadBase s (numberedTypeBase s seed)
    let namedBase := namedResultBase seedBase
    let oldT := refitGuard s T
    have earlierNamed := earlier.pastWindow
    simp only [raw,namedRename] at earlierNamed
    have typed : Nonempty (Derivation B Δ (literalMembership s.types τ)) :=
      exact_OpenCoverNamedLeafGrammarWindowK false s (lexicalBoundBase namedBase) oldT B β Δ
        bodyCtx τ index cod earlierNamed
    have rhs := exact_OpenCoverNamedResultWindow false s seedBase oldT B β Δ
      bodyCtx τ index cod earlierNamed
    let previous := rawCons binder cod
    obtain ⟨cell⟩ := canonicalCell (body := B) (Γ := Δ) binder cod
    have tail : Nonempty (Derivation B Δ (unary cellTail τ previous)) :=
      outputTransport cellTail cod τ ![previous] rhs
        ⟨Derivation.conjunctionRight (Derivation.conjunctionRight cell)⟩
    obtain ⟨arrow⟩ := cellEquation previous binder τ ⟨Derivation.conjunctionLeft cell⟩
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight cell)⟩ tail
    obtain ⟨parentType⟩ := earlier.resultArrow
    have resultEq : Nonempty (Derivation B Δ (eqn (result.relabel j) (rawCons binder τ))) :=
      ⟨trans parentType arrow⟩
    have atParent := renameInto parent j Δ keep
    simp only [windowRename,lambdaRename,raw,namedRename] at atParent
    apply exact_SelectedWindowContextExtension s base T V TV (namedMeasureBase M) B β Δ
      c (result.relabel j) (lambdaTerm binder (NumberedWindowInternalCoverNamedLeavesTargets.namedTerm 0 τ index))
      binder (goal.relabel j) atParent
    intro γ k Ξ _ parsed stay _ read
    let m := k ∘ j
    let fieldTy := τ.relabel k
    let inside := rawCons (binder.relabel k) (c.relabel k)
    have member := renameInto typed k Ξ stay
    rw [membershipRename] at member
    have selected : Nonempty (Derivation B Ξ (literalMembership (finiteCodes W) fieldTy)) := by
      rw [← codes]
      exact member
    obtain ⟨ok,shape⟩ := guards B γ Ξ fieldTy selected
    obtain ⟨run⟩ := exact_FreeWindowAtParsedContext s inner T TV (selectedValidity (boundSyntax TV V₀))
      M B γ Ξ inside fieldTy (index.relabel k) parsed read ok shape member
    have arrowEq := renameInto resultEq k Ξ stay
    simp only [eqnRelabel,rawConsRename,Term.relabel_relabel] at arrowEq
    obtain ⟨arrowEq⟩ := arrowEq
    rw [formulaRelabelComposition j k goal]
    simp only [goal,conjunctionRename,windowRename,eqnRelabel,rawConsRename,raw,namedRename]
    exact ⟨Derivation.conjunctionIntroduction
      (by simpa only [inside,binder,c,fieldTy,τ,index,m,Term.relabel_relabel,Q,lexicalResultBase,inner] using run)
      (by simpa only [binder,τ,m,Term.relabel_relabel] using arrowEq)⟩
  obtain ⟨both⟩ := objective
  exact ⟨⟨Derivation.conjunctionLeft both⟩,⟨Derivation.conjunctionRight both⟩⟩

#print axioms exact_FreeLambdaReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLambdaFreeReplayProofV2
