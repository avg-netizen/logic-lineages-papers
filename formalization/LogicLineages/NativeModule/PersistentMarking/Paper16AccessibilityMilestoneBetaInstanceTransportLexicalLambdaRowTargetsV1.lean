module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBinderWindowTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLayerTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaRowTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1 (discharged)

def lexicalLambdaRow {α : Type} (output old binder : OTerm α) : Formula α :=
  graph2 dischargeRequirements output old binder

def OpenLexicalLambdaRequirementRow : Prop :=
  ∀ (F Ann AnnArgs DeclArgs : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (dom child childOutput parentOutput : OTerm α),
    let Req := selectedTermRequirements F Ann AnnArgs DeclArgs
    D B Γ (unary Req childOutput child) →
    (D B Γ (unary Req parentOutput (lambdaTerm dom child)) ↔
      D B Γ (lexicalLambdaRow parentOutput childOutput dom))

def OpenLexicalLambdaRequirementChild : Prop :=
  ∀ (F Ann AnnArgs DeclArgs : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (dom child need : OTerm α) (goal : Formula α),
    let Req := selectedTermRequirements F Ann AnnArgs DeclArgs
    D B Γ (unary Req (suc need) (lambdaTerm dom child)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (childNeed : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (unary Req (suc childNeed) (child.relabel j)) →
      D B Δ (discharged childNeed (dom.relabel j) (suc (need.relabel j))) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaRowTargetsV1
