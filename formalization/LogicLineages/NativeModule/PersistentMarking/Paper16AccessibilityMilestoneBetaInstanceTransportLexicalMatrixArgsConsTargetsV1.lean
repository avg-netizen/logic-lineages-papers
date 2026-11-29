module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPairTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixArgsConsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc rawCons)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1

def OpenLexicalMatrixArgsCons : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (C : Program 4) (G : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth src dst head tail ty parsed out : OTerm α),
    let A := typedArgsPrograms s F Decl DA R TV HV
    D B Γ (lexicalMatrixBelow s F Decl DA R TV HV C G (rawCons head tail)) →
    D B Γ (matrixContextAt C input depth src dst) →
    D B Γ (parserGraph (suc parsed) dst) →
    D B Γ (lexicalReport A src (rawCons head tail) ty) →
    D B Γ (matrixColumnReport false G input depth (rawCons head tail) out) →
    D B Γ (lexicalReport A dst out ty)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixArgsConsTargetsV1
