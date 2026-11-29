module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliaryRowTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliaryInputsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1 (selectedTermRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportTargetsV1 (lexicalJoinReport)

def OpenLexicalAuxiliaryInputs : Prop :=
  ∀ (F Ann AnnArgs DeclArgs : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (dom cod fn arg fnTy argTy need : OTerm α) (goal : Formula α),
    let Req := selectedTermRequirements F Ann AnnArgs DeclArgs
    D B Γ (unary Ann fnTy fn) →
    D B Γ (unary Ann argTy arg) →
    D B Γ (unary Req (suc need) (auxiliaryTerm dom cod fn arg)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (fnNeed argNeed : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (fnTy.relabel j) (rawCons (dom.relabel j) (cod.relabel j))) →
      D B Δ (eqn (argTy.relabel j) (dom.relabel j)) →
      D B Δ (unary Req (suc fnNeed) (fn.relabel j)) →
      D B Δ (unary Req (suc argNeed) (arg.relabel j)) →
      D B Δ (lexicalJoinReport fnNeed argNeed (need.relabel j)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAuxiliaryInputsTargetsV1
