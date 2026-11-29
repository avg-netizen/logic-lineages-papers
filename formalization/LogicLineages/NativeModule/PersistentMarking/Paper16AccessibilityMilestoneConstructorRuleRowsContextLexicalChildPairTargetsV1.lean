module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalMemberFoldTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedPairTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawAnnotationsTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalChildPairTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseParsedFoldSyntaxProof (positiveGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)

/-- Preserve the literal focused endpoints and derive both lexical reports
at the common actual annotation chosen on the installed frame tape. -/
def OpenLexicalTypedChildPair : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (slot : Nat) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (ctx q w r index qs rs left right a b srcTy dstTy : OTerm α)
    (goal : Formula α),
    let Ann := annType F Decl
    let P := typedTermPrograms s F Decl DA R TV HV
    let A := typedArgsPrograms s F Decl DA R TV HV
    D B Γ (programGraph (frameSlot 0 1) index ![q,w,r]) →
    D B Γ (programGraph (frameSlot slot 0) qs ![q,w,r]) →
    D B Γ (programGraph (frameSlot slot 2) rs ![q,w,r]) →
    D B Γ (positiveGraph qs left) → D B Γ (positiveGraph rs right) →
    D B Γ (lexicalReport A ctx qs srcTy) → D B Γ (lexicalReport A ctx rs dstTy) →
    D B Γ (programGraph (pairedWith (typedFocus Ann) slot) (rawCons a b) ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (τ : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (unary Ann τ (a.relabel j)) → D B Δ (unary Ann τ (b.relabel j)) →
      D B Δ (memberGraph (left.relabel j) (a.relabel j)) →
      D B Δ (memberGraph (right.relabel j) (b.relabel j)) →
      D B Δ (lexicalReport P (ctx.relabel j) (a.relabel j) τ) →
      D B Δ (lexicalReport P (ctx.relabel j) (b.relabel j) τ) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLexicalChildPairTargetsV1
