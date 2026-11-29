module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1

def OpenLexicalMatrixPoint : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (C : Program 4) (G : Program 3)
    (term : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw input depth src dst ty parsed out : OTerm α),
    let P := matrixLexicalPrograms s F Decl DA R TV HV term
    D B Γ (lexicalMatrixAt s F Decl DA R TV HV C G raw) →
    D B Γ (matrixContextAt C input depth src dst) →
    D B Γ (parserGraph (suc parsed) dst) →
    D B Γ (lexicalReport P src raw ty) →
    D B Γ (matrixColumnReport term G input depth raw out) →
    D B Γ (lexicalReport P dst out ty)

def OpenLexicalMatrixChild : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (C : Program 4) (G : Program 3)
    (term : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw child input depth src dst ty parsed : OTerm α) (goal : Formula α),
    let P := matrixLexicalPrograms s F Decl DA R TV HV term
    D B Γ (ltF child raw) →
    D B Γ (lexicalMatrixBelow s F Decl DA R TV HV C G raw) →
    D B Γ (matrixContextAt C input depth src dst) →
    D B Γ (parserGraph (suc parsed) dst) →
    D B Γ (lexicalReport P src child ty) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (out : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (matrixColumnReport term G (input.relabel j) (depth.relabel j) (child.relabel j) out) →
      D B Δ (lexicalReport P (dst.relabel j) out (ty.relabel j)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildTargetsV1
