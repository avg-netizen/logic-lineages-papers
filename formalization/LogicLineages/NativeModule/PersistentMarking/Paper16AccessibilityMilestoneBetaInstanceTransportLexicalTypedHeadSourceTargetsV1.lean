module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadSourceTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadTargetsV1
  (LexicalHeadReports LexicalNumberedTypeReports)

def OpenLexicalTypedOrdinarySource : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx head args ty : OTerm α) (goal : Formula α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let A := typedArgsPrograms s F Decl DA R TV HV
    D B Γ (lexicalReport P ctx (ordinaryKey head args) ty) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (fieldTypes : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      LexicalHeadReports s HV B Δ (head.relabel j) →
      D B Δ (unary Decl (ty.relabel j) (head.relabel j)) →
      D B Δ (unary DA fieldTypes (head.relabel j)) →
      D B Δ (lexicalReport A (ctx.relabel j) (args.relabel j) fieldTypes) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def OpenLexicalTypedNumberedSource : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx head ty mark base extras reported : OTerm α) (goal : Formula α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let A := typedArgsPrograms s F Decl DA R TV HV
    D B Γ (lexicalReport P ctx (numberedTerm head ty mark base extras) reported) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (fieldTypes extraTypes : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (reported.relabel j) (ty.relabel j)) →
      LexicalHeadReports s HV B Δ (head.relabel j) →
      LexicalNumberedTypeReports s TV B Δ (ty.relabel j) →
      D B Δ (unary DA fieldTypes (head.relabel j)) →
      D B Δ (lexicalReport A (ctx.relabel j) (base.relabel j) fieldTypes) →
      D B Δ (lexicalReport A (ctx.relabel j) (extras.relabel j) extraTypes) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadSourceTargetsV1
