module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalHeadRowsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliaryRowTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1 (selectedTermRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportTargetsV1 (lexicalJoinReport)

def OpenLexicalAuxiliaryRequirements : Prop :=
  ∀ (F Ann AnnArgs DeclArgs : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (dom cod fn arg fnNeed argNeed need : OTerm α),
    let Req := selectedTermRequirements F Ann AnnArgs DeclArgs
    D B Γ (unary Ann (rawCons dom cod) fn) →
    D B Γ (unary Ann dom arg) →
    D B Γ (unary Req (suc fnNeed) fn) →
    D B Γ (unary Req (suc argNeed) arg) →
    (D B Γ (unary Req (suc need) (auxiliaryTerm dom cod fn arg)) ↔
      D B Γ (lexicalJoinReport fnNeed argNeed need))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliaryRowTargetsV1
