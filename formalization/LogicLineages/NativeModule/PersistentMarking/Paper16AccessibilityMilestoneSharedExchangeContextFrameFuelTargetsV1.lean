module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1

/-! Check the exact spent iterations and select the original child
budget within the unchanged wrapped-witness loop. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFrameFuelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1 (successorCount)

def OpenContextChildBudget : Prop :=
  ∀ (steps : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (first second third count cap : OTerm α) (goal : Formula α),
    D B Γ (ltF (successorCount steps first) (suc count)) →
    D B Γ (ltF (successorCount steps second) (suc count)) →
    D B Γ (ltF (successorCount steps third) (suc count)) →
    D B Γ (ltF count (suc cap)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (n bound : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (ltF (first.relabel j) (suc n)) →
      D B Δ (ltF (second.relabel j) (suc n)) →
      D B Δ (ltF (third.relabel j) (suc n)) →
      D B Δ (ltF (successorCount steps n) (suc (count.relabel j))) →
      D B Δ (ltF n (suc (cap.relabel j))) →
      D B Δ (programGraph wrappedFuelLoop bound ![n,cap.relabel j]) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def OpenContextPackAtBudget : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (fields : List (OTerm α)) (tag small large cap low high : OTerm α),
    D B Γ (programGraph wrappedFuelLoop low ![small,cap]) →
    D B Γ (programGraph wrappedFuelLoop high ![large,cap]) →
    D B Γ (ltF (successorCount (fields.length+1) small) (suc large)) →
    D B Γ (ltF tag (suc cap)) →
    (∀ t ∈ fields, D B Γ (ltF t (suc low))) →
    D B Γ (ltF (rawCons tag (packedBody fields)) (suc high))

def OpenContextLambdaAtBudget : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (cert small large cap low high : OTerm α),
    D B Γ (programGraph wrappedFuelLoop low ![small,cap]) →
    D B Γ (programGraph wrappedFuelLoop high ![large,cap]) →
    D B Γ (ltF (suc small) (suc large)) → D B Γ (ltF cert (suc low)) →
    D B Γ (ltF (lambdaWitnessTerm cert) (suc high))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFrameFuelTargetsV1
