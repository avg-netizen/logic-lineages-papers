module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarAuxParentTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureApplicationsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (typesTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarTargetsV1 (MeasuredTerm)

def OpenLambdaGrammar : Prop :=
  ∀ (F : Program 1) (s : Settings) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (dom body m d w state terms args : OTerm α) (goal : Formula α),
    D B Γ (memberGraph (typesTerm s α) dom) →
    MeasuredTerm F s B Γ body m d w state terms args →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (p d w state terms args : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      MeasuredTerm F s B Δ (lambdaTerm (dom.relabel j) (body.relabel j)) p d w state terms args →
      D B Δ (goal.relabel j)) → D B Γ goal

def OpenAuxiliaryGrammar : Prop :=
  ∀ (F : Program 1) (s : Settings) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (dom cod fn arg mf df wf fs ft fa ma da wa sₐ tₐ aₐ : OTerm α)
    (goal : Formula α),
    D B Γ (memberGraph (typesTerm s α) dom) →
    D B Γ (memberGraph (typesTerm s α) cod) →
    MeasuredTerm F s B Γ fn mf df wf fs ft fa →
    MeasuredTerm F s B Γ arg ma da wa sₐ tₐ aₐ →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (p d w state terms args : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      MeasuredTerm F s B Δ
        (auxiliaryTerm (dom.relabel j) (cod.relabel j) (fn.relabel j) (arg.relabel j))
        p d w state terms args → D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureApplicationsTargetsV1
