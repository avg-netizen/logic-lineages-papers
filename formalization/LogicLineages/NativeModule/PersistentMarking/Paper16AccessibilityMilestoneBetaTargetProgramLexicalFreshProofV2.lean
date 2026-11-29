module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFreshTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramAlignedSupportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictImageRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictForkRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaAcceptedChildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFreshProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (equalEqn outputTransport)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel zRelabel)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePairChecks (exact_OpenFieldConsInjective)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralSingletonLambdaAcceptedChildProof (rawLambdaTermRename)
open NumberedWindowInternalLiteralStrictImageRetapeProof (exact_OpenStrictRetapeTypeAndRaw)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictWindowTypeMove)
open NumberedWindowInternalLiteralStrictForkRetapeProof (exact_OpenStrictArrowRetape)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (atomRename')
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalOpenProofV1 (exact_LexicalResultLambdaChild)
open Paper16AccessibilityMilestoneBetaTargetProgramAlignedSupportProofV1 (exact_AddressReportRetape)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalTargetsV2 (lexicalResultBase)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFreshTargetsV2

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_AlignLambdaTypes : AlignLambdaTypes := by
  intro B α Γ result bind childTy dom cod lexical parsed
  have fromLexical := outputTransport fieldCons (rawCons bind childTy) result ![bind,childTy]
    (lexical.map symm) (consGraph bind childTy)
  have fromParsed := outputTransport fieldCons (rawCons dom cod) result ![dom,cod]
    (parsed.map symm) (consGraph dom cod)
  obtain ⟨l⟩ := fromLexical
  obtain ⟨p⟩ := fromParsed
  have pair := closedApply (exact_OpenFieldConsInjective B α result bind childTy dom cod)
    ⟨Derivation.conjunctionIntroduction l p⟩
  simp only [equalEqn] at pair
  obtain ⟨same⟩ := pair
  exact ⟨⟨Derivation.conjunctionLeft same⟩,⟨Derivation.conjunctionRight same⟩⟩

private theorem moveLambda (fn bind dom body : OTerm α)
    (shape : D B Γ (eqn fn (rawLambdaTerm bind body))) (same : D B Γ (eqn bind dom)) :
    D B Γ (eqn fn (rawLambdaTerm dom body)) := by
  let rest := rawCons body z
  let tag : OTerm α := numeral 2
  have fields := exact_OpenStrictArrowRetape bind rest dom rest same ⟨refl rest⟩
  obtain ⟨converted⟩ := exact_OpenStrictArrowRetape tag (rawCons bind rest) tag (rawCons dom rest)
    ⟨refl tag⟩ fields
  obtain ⟨old⟩ := shape
  exact ⟨trans old converted⟩

theorem exact_FreshRawInstanceFromLexical : FreshRawInstanceFromLexical := by
  intro s seed T V TV M U substitute B α Γ u ctx result dom cod fn arg bind body goal
    uAddr uFree parsed lambda fnWin argWin finish
  let base := lexicalResultBase s seed T
  let Q := joinedAuxiliaryWindow s base T V TV M
  have literal := exact_OpenStrictRetapeTypeAndRaw Q ctx result result fn (rawLambdaTerm bind body) (suc z)
    ⟨refl result⟩ lambda fnWin
  apply exact_LexicalResultLambdaChild s seed T V TV M B α Γ ctx bind body result goal literal
  intro β j Δ childTy keep lexical
  have parsed' := renameInto parsed j Δ keep
  simp only [eqnRelabel,rawConsRename] at parsed'
  obtain ⟨domain,codomain⟩ := exact_AlignLambdaTypes B β Δ (result.relabel j) (bind.relabel j) childTy
    (dom.relabel j) (cod.relabel j) lexical.resultArrow parsed'
  have addr := renameInto uAddr j Δ keep
  rw [addressReportRename] at addr
  have free := renameInto uFree j Δ keep
  rw [atomRename'] at free
  have argAt := renameInto argWin j Δ keep
  rw [windowRename] at argAt
  have newAddr := exact_AddressReportRetape B β Δ (u.relabel j) (ctx.relabel j) (dom.relabel j)
    (arg.relabel j) (ctx.relabel j) (bind.relabel j) (arg.relabel j)
    addr ⟨refl _⟩ (domain.map symm) ⟨refl _⟩
  have newArg := strictWindowTypeMove Q (ctx.relabel j) (dom.relabel j) (bind.relabel j)
    (arg.relabel j) (domain.map symm) argAt
  have lamHere := renameInto lambda j Δ keep
  simp only [eqnRelabel,rawLambdaTermRename] at lamHere
  have formed := moveLambda (fn.relabel j) (bind.relabel j) (dom.relabel j) (body.relabel j)
    lamHere domain
  apply substitute B β Δ (u.relabel j) (ctx.relabel j) (bind.relabel j) (body.relabel j)
    (result.relabel j) childTy (arg.relabel j) (goal.relabel j) lexical newAddr free newArg
  intro γ k Θ r retain ran window
  have both (f : Formula α) (mem : f ∈ Γ) : f.relabel (k ∘ j) ∈ Θ := by
    simpa only [formulaRelabelComposition] using retain _ (keep f mem)
  have sameTy := renameInto codomain k Θ retain
  simp only [eqnRelabel] at sameTy
  have resultWindow := strictWindowTypeMove Q ((ctx.relabel j).relabel k) (childTy.relabel k)
    ((cod.relabel j).relabel k) r sameTy window
  have shaped := renameInto formed k Θ retain
  simp only [eqnRelabel,rawLambdaTermRename] at shaped
  have final := finish γ (k ∘ j) Θ r both
    (by simpa only [Term.relabel_relabel] using shaped)
    (by simpa only [Term.relabel_relabel] using ran)
    (by simpa only [Term.relabel_relabel] using resultWindow)
  simpa only [formulaRelabelComposition] using final

#print axioms exact_AlignLambdaTypes
#print axioms exact_FreshRawInstanceFromLexical

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFreshProofV2
