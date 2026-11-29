module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalHeadRowsTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalNumberedInputsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc unary)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1

def OpenLexicalNumberedInputs : Prop :=
  ∀ (F Ann AnnArgs DeclArgs : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (head ty mark base extras actual expected baseOut extrasOut need : OTerm α),
    let Req := selectedTermRequirements F Ann AnnArgs DeclArgs
    let ReqArgs := selectedArgsRequirements F Ann AnnArgs DeclArgs
    D B Γ (unary AnnArgs actual base) →
    D B Γ (unary DeclArgs expected head) →
    D B Γ (unary ReqArgs baseOut base) →
    D B Γ (unary ReqArgs extrasOut extras) →
    (D B Γ (unary Req (suc need) (numberedTerm head ty mark base extras)) ↔
      D B Γ (eqn actual expected ⊓ graph2 joinRequirements (suc need) baseOut extrasOut))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalNumberedInputsTargetsV1
