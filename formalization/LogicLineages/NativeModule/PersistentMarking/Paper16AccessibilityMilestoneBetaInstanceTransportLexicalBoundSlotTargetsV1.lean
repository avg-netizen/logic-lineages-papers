module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAtomicRowsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFixedRequirementTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundSlotTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1 (selectedTermRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalWindowReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaTargetsV1 (LexicalStaticTermReports)

def OpenLexicalBoundSlot : Prop :=
  ∀ (F V Ann Adm AnnArgs DeclArgs : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx ty index parsed : OTerm α),
    let Req := selectedTermRequirements F Ann AnnArgs DeclArgs
    LexicalStaticTermReports B Γ V Ann Adm (namedTerm 1 ty index) ty →
    D B Γ (parserGraph (suc parsed) ctx) →
    (D B Γ (lexicalWindowReport V Ann Adm Req ctx (namedTerm 1 ty index) ty) ↔
      D B Γ (programGraph slotCheck (suc z) ![index,ctx,ty]))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundSlotTargetsV1
