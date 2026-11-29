module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

/-! Read the selected exchange column from the actual earlier table at its physical pair key. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePairReportsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalMultiplicationLawsProof (mul)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open ID1Completion.InternalLessThan (constantOne)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparsePair (pairTerm)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1

def exchangeStepColumn (terms : Bool) (H : Program 2) (Dec : Program 1) (Bag : Program 2) : Program 4 :=
  if terms then exchangeTermStage H Dec Bag else exchangeArgsStage

def exchangePredecessor {α : Type} (leftTag leftBody b : OTerm α) : OTerm α :=
  let a := rawCons leftTag leftBody
  add (mul (add a b) (add a b)) (pairTerm leftTag leftBody)

def ExchangePredecessorReport : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (tag body b : OTerm α),
    D B Γ (eqn (suc (exchangePredecessor tag body b)) (pairTerm (rawCons tag body) b))

def OpenExchangeStageProjection : Prop :=
  ∀ (terms : Bool) (H : Program 2) (Dec : Program 1) (Bag : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b prior old value : OTerm α),
    D B Γ (eqn (suc prior) (pairTerm a b)) →
    G B Γ (scratchTable (constantOne 2) (exchangeStage H Dec Bag)) old ![prior,z,z] →
    (G B Γ (exchangeProjection terms H Dec Bag) value ![a,b] ↔
      G B Γ (exchangeStepColumn terms H Dec Bag) value ![prior,old,z,z])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePairReportsTargetsV1
