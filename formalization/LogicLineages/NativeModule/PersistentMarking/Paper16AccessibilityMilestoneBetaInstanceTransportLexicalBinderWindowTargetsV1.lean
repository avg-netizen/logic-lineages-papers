module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBinderWindowTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc rawCons unary)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementsHold)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1 (discharged)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalWindowReport)

def OpenLexicalBinderHolds : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (old binder ctx need : OTerm α),
    D B Γ (discharged old binder (suc need)) →
    (D B Γ (requirementsHold old (rawCons binder ctx)) ↔
      D B Γ (requirementsHold need ctx))

/-- Open formation under the exact original pushed context, from the
actual typed raw child and the parent's discharged lexical report. -/
def OpenLexicalBinderWindow : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (V Ann Adm Req : Program 1) (ctx binder raw ty parsed old need : OTerm α),
    D B Γ (unary V (suc z) raw) →
    D B Γ (unary Adm (suc z) raw) →
    D B Γ (unary Ann ty raw) →
    D B Γ (unary Req (suc old) raw) →
    D B Γ (parserGraph (suc parsed) ctx) →
    D B Γ (discharged old binder (suc need)) →
    D B Γ (requirementsHold need ctx) →
    D B Γ (lexicalWindowReport V Ann Adm Req (rawCons binder ctx) raw ty)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBinderWindowTargetsV1
