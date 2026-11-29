module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPairTargetsV1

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

def OpenLexicalMatrixPair : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (C : Program 4) (G : Program 3)
    (useTermLeft useTermRight : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw left right input depth src dst tyLeft tyRight parsed : OTerm α) (goal : Formula α),
    let P := matrixLexicalPrograms s F Decl DA R TV HV useTermLeft
    let Q := matrixLexicalPrograms s F Decl DA R TV HV useTermRight
    D B Γ (ltF left raw) →
    D B Γ (ltF right raw) →
    D B Γ (lexicalMatrixBelow s F Decl DA R TV HV C G raw) →
    D B Γ (matrixContextAt C input depth src dst) →
    D B Γ (parserGraph (suc parsed) dst) →
    D B Γ (lexicalReport P src left tyLeft) →
    D B Γ (lexicalReport Q src right tyRight) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (imageLeft imageRight : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (matrixColumnReport useTermLeft G (input.relabel j) (depth.relabel j) (left.relabel j) imageLeft) →
      D B Δ (matrixColumnReport useTermRight G (input.relabel j) (depth.relabel j) (right.relabel j) imageRight) →
      D B Δ (lexicalReport P (dst.relabel j) imageLeft (tyLeft.relabel j)) →
      D B Δ (lexicalReport Q (dst.relabel j) imageRight (tyRight.relabel j)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPairTargetsV1
