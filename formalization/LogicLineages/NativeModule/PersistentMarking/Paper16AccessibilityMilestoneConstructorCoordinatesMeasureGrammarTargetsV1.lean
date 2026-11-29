module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureRowsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverArgumentMemoGrammarTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSharedOwnScratchTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalChosenAuxMeasureCombineOpenTargets (codePair)
open NumberedWindowInternalCoverArgumentMemoGrammarTargets (ArgumentHit)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverSharedOwnScratchTargets (OwnOccurrence)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (headsTerm typesTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1
  (actualTermMeasure actualArgsMeasure)

structure MeasuredTerm (F : Program 1) (s : Settings) (B : Positive (Fin 1))
    {α : Type} (Γ : List (Formula α)) (raw m d w state terms args : OTerm α) : Prop where
  measure : D B Γ (unary (actualTermMeasure F) m raw)
  pair : D B Γ (codePair m d w)
  grammar : OwnOccurrence s B Γ d w state terms args raw

structure MeasuredArgs (F : Program 1) (s : Settings) (B : Positive (Fin 1))
    {α : Type} (Γ : List (Formula α)) (raw m d w state terms args : OTerm α) : Prop where
  measure : D B Γ (unary (actualArgsMeasure F) m raw)
  pair : D B Γ (codePair m d w)
  grammar : ArgumentHit s B Γ d w state terms args raw

def OpenArgsConsGrammar : Prop :=
  ∀ (F : Program 1) (s : Settings) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (h t mh dh wh hs hts has mt dt wt ts tts tas : OTerm α) (goal : Formula α),
    MeasuredTerm F s B Γ h mh dh wh hs hts has →
    MeasuredArgs F s B Γ t mt dt wt ts tts tas →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (m d w state terms args : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      MeasuredArgs F s B Δ (rawCons (h.relabel j) (t.relabel j)) m d w state terms args →
      D B Δ (goal.relabel j)) → D B Γ goal

def OpenOrdinaryGrammar : Prop :=
  ∀ (F : Program 1) (s : Settings) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (h a m d w state terms args : OTerm α) (goal : Formula α),
    D B Γ (memberGraph (headsTerm s α) h) →
    MeasuredArgs F s B Γ a m d w state terms args →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (p d w state terms args : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      MeasuredTerm F s B Δ (ordinaryKey (h.relabel j) (a.relabel j)) p d w state terms args →
      D B Δ (goal.relabel j)) → D B Γ goal

def OpenNumberedGrammar : Prop :=
  ∀ (F : Program 1) (s : Settings) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (h ty label l r ml dl wl ls lt la mr dr wr rs rt ra : OTerm α)
    (goal : Formula α),
    D B Γ (memberGraph (headsTerm s α) h) →
    D B Γ (memberGraph (typesTerm s α) ty) →
    MeasuredArgs F s B Γ l ml dl wl ls lt la →
    MeasuredArgs F s B Γ r mr dr wr rs rt ra →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (p d w state terms args : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      MeasuredTerm F s B Δ
        (numberedTerm (h.relabel j) (ty.relabel j) (label.relabel j) (l.relabel j) (r.relabel j))
        p d w state terms args →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarTargetsV1
