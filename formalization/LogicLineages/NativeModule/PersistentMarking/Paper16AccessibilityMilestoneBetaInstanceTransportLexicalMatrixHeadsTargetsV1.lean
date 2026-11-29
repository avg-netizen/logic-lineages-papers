module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPairTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadSourceTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixHeadsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1

def OpenLexicalMatrixOrdinary : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (C : Program 4) (G : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth src dst head args ty parsed out : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let raw := ordinaryKey head args
    D B Γ (lexicalMatrixBelow s F Decl DA R TV HV C G raw) →
    D B Γ (matrixContextAt C input depth src dst) →
    D B Γ (parserGraph (suc parsed) dst) →
    D B Γ (lexicalReport P src raw ty) →
    D B Γ (matrixColumnReport true G input depth raw out) →
    D B Γ (lexicalReport P dst out ty)

def OpenLexicalMatrixNumbered : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (C : Program 4) (G : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth src dst head ty mark base extras reported parsed out : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    let raw := numberedTerm head ty mark base extras
    D B Γ (lexicalMatrixBelow s F Decl DA R TV HV C G raw) →
    D B Γ (matrixContextAt C input depth src dst) →
    D B Γ (parserGraph (suc parsed) dst) →
    D B Γ (lexicalReport P src raw reported) →
    D B Γ (matrixColumnReport true G input depth raw out) →
    D B Γ (lexicalReport P dst out reported)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixHeadsTargetsV1
