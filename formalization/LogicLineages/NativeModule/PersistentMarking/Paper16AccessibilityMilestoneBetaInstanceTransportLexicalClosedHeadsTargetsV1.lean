module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadSourceTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalClosedHeadsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)

def OpenLexicalClosedOrdinary : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx head ty : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    D B Γ (lexicalReport P ctx (ordinaryKey head z) ty) →
    D B Γ (lexicalReport P z (ordinaryKey head z) ty)

def OpenLexicalClosedNumbered : Prop :=
  ∀ (s : Settings) (F Decl DA R TV HV : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx head ty mark reported : OTerm α),
    let P := typedTermPrograms s F Decl DA R TV HV
    D B Γ (lexicalReport P ctx (numberedTerm head ty mark z z) reported) →
    D B Γ (lexicalReport P z (numberedTerm head ty mark z z) reported)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalClosedHeadsTargetsV1
