module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermRouteTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePairReportsTargetsV2

/-! A physical exchange branch and its actual earlier pair table at any two packed endpoints. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalLessThan (constantOne)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAuxExchangeMemoStepTargets (rawSource rawTarget)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePair (pairTerm)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeTermRouteTargetsV1 (exchangeRouteAt)
open SourceComputabilityFormulaSupportProof (numeral)

def exchangePartAt (H : Program 2) (Dec : Program 1) (Bag : Program 2) (left right : Nat) : Program 4 :=
  exchangeRouteAt left right [(2,exchangeLambda),(4,exchangeOrdinary H Dec Bag),
    (5,exchangeNumbered H Bag),(6,exchangeAuxiliary)]

def packedEndpoint {α : Type} (tag : Nat) (fields : List (OTerm α)) : OTerm α :=
  rawCons (numeral tag) (packedBody fields)

def PackedExchangePairCases : Prop :=
  ∀ (H : Program 2) (Dec : Program 1) (Bag : Program 2) (left right : Nat)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (fs gs : List (OTerm α)) (output : OTerm α) (goal : Formula α),
    let a := packedEndpoint left fs
    let b := packedEndpoint right gs
    let R := exchangeStage H Dec Bag
    let part := exchangePartAt H Dec Bag left right
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (prior old : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (eqn (suc prior) (pairTerm (a.relabel j) (b.relabel j))) →
      G B Δ (scratchTable (constantOne 2) R) old ![prior,z,z] →
      G B Δ rawSource (a.relabel j) ![prior,old,z,z] →
      G B Δ rawTarget (b.relabel j) ![prior,old,z,z] →
      (G B Δ part (output.relabel j) ![prior,old,z,z] ↔
        G B Δ (exchangeProjection true H Dec Bag) (output.relabel j) ![a.relabel j,b.relabel j]) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1
