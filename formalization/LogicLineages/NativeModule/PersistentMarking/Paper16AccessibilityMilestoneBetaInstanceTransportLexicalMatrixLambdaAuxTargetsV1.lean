module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliarySourceTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaAuxTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1

def OpenLexicalMatrixLambda : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (C : Program 4) (G : Program 3),
    OpenLexicalMatrixContextPush C →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (input depth src dst dom body ty parsed out : OTerm α),
      let P := typedTermPrograms s F Decl DA R TV HV
      D B Γ (lexicalMatrixBelow s F Decl DA R TV HV C G (lambdaTerm dom body)) →
      D B Γ (matrixContextAt C input depth src dst) →
      D B Γ (parserGraph (suc parsed) dst) →
      D B Γ (lexicalReport P src (lambdaTerm dom body) ty) →
      D B Γ (matrixColumnReport true G input depth (lambdaTerm dom body) out) →
      D B Γ (lexicalReport P dst out ty)

def OpenLexicalMatrixAuxiliary : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (C : Program 4) (G : Program 3)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth src dst dom cod fn arg ty parsed out : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    D B Γ (lexicalMatrixBelow s F Decl DA R TV HV C G (auxiliaryTerm dom cod fn arg)) →
    D B Γ (matrixContextAt C input depth src dst) →
    D B Γ (parserGraph (suc parsed) dst) →
    D B Γ (lexicalReport P src (auxiliaryTerm dom cod fn arg) ty) →
    D B Γ (matrixColumnReport true G input depth (auxiliaryTerm dom cod fn arg) out) →
    D B Γ (lexicalReport P dst out ty)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaAuxTargetsV1
