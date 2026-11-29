module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixInputTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
  (lexicalMatrixBelow matrixLexicalPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)

def OpenLexicalMatrixInputRetape : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (C : Program 4) (G : Program 3)
    (column : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (old raw input depth src ty out : OTerm α),
    let P := matrixLexicalPrograms s F Decl DA R TV HV column
    D B Γ (eqn old raw) →
    D B Γ (lexicalMatrixBelow s F Decl DA R TV HV C G old) →
    D B Γ (lexicalReport P src old ty) →
    D B Γ (matrixColumnReport column G input depth old out) →
    D B Γ (lexicalMatrixBelow s F Decl DA R TV HV C G raw) ∧
    D B Γ (lexicalReport P src raw ty) ∧
    D B Γ (matrixColumnReport column G input depth raw out)

def OpenLexicalObservedType : Prop :=
  ∀ (P : LexicalPrograms) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx raw observed expected : OTerm α),
    D B Γ (lexicalReport P ctx raw observed) →
    D B Γ (unary P.annotation expected raw) →
    D B Γ (eqn observed expected)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixInputTargetsV1
