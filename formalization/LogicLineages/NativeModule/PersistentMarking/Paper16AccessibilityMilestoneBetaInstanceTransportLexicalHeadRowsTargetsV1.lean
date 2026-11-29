module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCompareOpenTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalHeadRowsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc unary)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportTargetsV1 (lexicalJoinReport)

def OpenLexicalOrdinaryRequirements : Prop :=
  ∀ (F Ann AnnArgs DeclArgs : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (head args actual expected need : OTerm α),
    let Req := selectedTermRequirements F Ann AnnArgs DeclArgs
    let ReqArgs := selectedArgsRequirements F Ann AnnArgs DeclArgs
    D B Γ (unary AnnArgs actual args) →
    D B Γ (unary DeclArgs expected head) →
    (D B Γ (unary Req (suc need) (ordinaryKey head args)) ↔
      D B Γ (eqn actual expected ⊓ unary ReqArgs (suc need) args))

def OpenLexicalNumberedRequirements : Prop :=
  ∀ (F Ann AnnArgs DeclArgs : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (head ty mark base extras actual expected baseNeed extrasNeed need : OTerm α),
    let Req := selectedTermRequirements F Ann AnnArgs DeclArgs
    let ReqArgs := selectedArgsRequirements F Ann AnnArgs DeclArgs
    D B Γ (unary AnnArgs actual base) →
    D B Γ (unary DeclArgs expected head) →
    D B Γ (unary ReqArgs (suc baseNeed) base) →
    D B Γ (unary ReqArgs (suc extrasNeed) extras) →
    (D B Γ (unary Req (suc need) (numberedTerm head ty mark base extras)) ↔
      D B Γ (eqn actual expected ⊓ lexicalJoinReport baseNeed extrasNeed need))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalHeadRowsTargetsV1
