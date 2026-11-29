module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaRowTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc z unary)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalWindowReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
  (selectedTermRequirements)

def LexicalStaticTermReports {α : Type} (B : Positive (Fin 1)) (Γ : List (Formula α))
    (V Ann Adm : Program 1) (raw ty : OTerm α) : Prop :=
  D B Γ (unary V (suc z) raw) ∧ D B Γ (unary Adm (suc z) raw) ∧ D B Γ (unary Ann ty raw)

def OpenLexicalTypedLambdaBody : Prop :=
  ∀ (F V Ann Adm AnnArgs DeclArgs : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx dom body cod : OTerm α),
    let Req := selectedTermRequirements F Ann AnnArgs DeclArgs
    LexicalStaticTermReports B Γ V Ann Adm body cod →
    D B Γ (lexicalWindowReport V Ann Adm Req ctx (lambdaTerm dom body) (rawCons dom cod)) →
    D B Γ (lexicalWindowReport V Ann Adm Req (rawCons dom ctx) body cod)

def OpenLexicalTypedLambdaIntro : Prop :=
  ∀ (F V Ann Adm AnnArgs DeclArgs : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx dom body cod parsed : OTerm α),
    let Req := selectedTermRequirements F Ann AnnArgs DeclArgs
    LexicalStaticTermReports B Γ V Ann Adm (lambdaTerm dom body) (rawCons dom cod) →
    D B Γ (parserGraph (suc parsed) ctx) →
    D B Γ (lexicalWindowReport V Ann Adm Req (rawCons dom ctx) body cod) →
    D B Γ (lexicalWindowReport V Ann Adm Req ctx (lambdaTerm dom body) (rawCons dom cod))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaTargetsV1
