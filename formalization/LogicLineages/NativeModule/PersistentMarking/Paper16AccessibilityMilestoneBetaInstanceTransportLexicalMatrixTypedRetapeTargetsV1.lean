module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)

def OpenLexicalResultRetape : Prop :=
  ∀ (P : LexicalPrograms) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx x y ty : OTerm α),
    D B Γ (eqn x y) →
    D B Γ (lexicalReport P ctx x ty) →
    D B Γ (lexicalReport P ctx y ty)

def OpenLexicalMatrixResultTransport : Prop :=
  ∀ (P : LexicalPrograms) (G : Program 3) (term : Bool)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw input depth dst ty expected actual : OTerm α),
    D B Γ (matrixColumnReport term G input depth raw expected) →
    D B Γ (matrixColumnReport term G input depth raw actual) →
    D B Γ (lexicalReport P dst expected ty) →
    D B Γ (lexicalReport P dst actual ty)

def OpenLexicalEmptyRequirementContext : Prop :=
  ∀ (P : LexicalPrograms) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst raw ty parsed : OTerm α),
    D B Γ (lexicalReport P src raw ty) →
    D B Γ (unary P.requirements (suc z) raw) →
    D B Γ (parserGraph (suc parsed) dst) →
    D B Γ (lexicalReport P dst raw ty)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeTargetsV1
