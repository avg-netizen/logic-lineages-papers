module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinPositiveTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairSourceTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc unary)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1 (joinRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementsHold)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaTargetsV1 (LexicalStaticTermReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)

def OpenLexicalUnaryPairCases : Prop :=
  ∀ (P Q : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (rawLeft rawRight : OTerm α) (goal : Formula α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (left right : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (unary P left (rawLeft.relabel j)) →
      D B Δ (unary Q right (rawRight.relabel j)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def OpenLexicalTypedJoinedSource : Prop :=
  ∀ (P Q : LexicalPrograms) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx rawLeft rawRight tyLeft tyRight parsed joined : OTerm α) (goal : Formula α),
    LexicalStaticTermReports B Γ P.syntaxGuard P.annotation P.admission rawLeft tyLeft →
    LexicalStaticTermReports B Γ Q.syntaxGuard Q.annotation Q.admission rawRight tyRight →
    D B Γ (parserGraph (suc parsed) ctx) →
    D B Γ (requirementsHold joined ctx) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (left right : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (unary P.requirements left (rawLeft.relabel j)) →
      D B Δ (unary Q.requirements right (rawRight.relabel j)) →
      D B Δ (graph2 joinRequirements (suc (joined.relabel j)) left right)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)), (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (lexicalReport P (ctx.relabel j) (rawLeft.relabel j) (tyLeft.relabel j)) →
      D B Δ (lexicalReport Q (ctx.relabel j) (rawRight.relabel j) (tyRight.relabel j)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairSourceTargetsV1
