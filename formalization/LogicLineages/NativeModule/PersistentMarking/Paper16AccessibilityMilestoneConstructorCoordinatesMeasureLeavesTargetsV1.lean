module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarNamedLeafTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarTypeLeafTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureLeavesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalChosenAuxMeasureCombineOpenTargets (codePair)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverTypeLeavesTargets (typeLeafTerm)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (typesTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1
  (actualTermMeasure actualArgsMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureGrammarTargetsV1
  (MeasuredTerm MeasuredArgs)

def OpenNamedMeasure : Prop :=
  ∀ (F : Program 1) (bound : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty name m : OTerm α),
    D B Γ (codePair m (suc z) name) →
    D B Γ (unary (actualTermMeasure F) m (namedTerm bound.toNat ty name))

def OpenBottomMeasure : Prop :=
  ∀ (F : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ty : OTerm α),
    D B Γ (unary (actualTermMeasure F) (suc (suc z)) (typeLeafTerm ty))

def OpenEmptyArgsMeasure : Prop :=
  ∀ (F : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)),
    D B Γ (unary (actualArgsMeasure F) z z)

def OpenNamedGrammar : Prop :=
  ∀ (F : Program 1) (s : Settings) (bound : Bool) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ty name : OTerm α) (goal : Formula α),
    D B Γ (memberGraph (typesTerm s α) ty) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (m state terms args : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      MeasuredTerm F s B Δ (namedTerm bound.toNat (ty.relabel j) (name.relabel j))
        m (suc z) (name.relabel j) state terms args →
      D B Δ (goal.relabel j)) → D B Γ goal

def OpenBottomGrammar : Prop :=
  ∀ (F : Program 1) (s : Settings) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ty : OTerm α) (goal : Formula α),
    D B Γ (memberGraph (typesTerm s α) ty) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (state terms args : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      MeasuredTerm F s B Δ (typeLeafTerm (ty.relabel j)) (suc (suc z)) (suc z) z state terms args →
      D B Δ (goal.relabel j)) → D B Γ goal

def OpenEmptyArgsGrammar : Prop :=
  ∀ (F : Program 1) (s : Settings) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (goal : Formula α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (state terms args : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      MeasuredArgs F s B Δ z z z z state terms args → D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasureLeavesTargetsV1
