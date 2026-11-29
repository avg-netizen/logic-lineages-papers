module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1

/-! A literal original node tag gives an explicit object-order gap
above the node's actual sparse field spine. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextTagOffsetTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1 (successorCount)

def OpenSparseTagTailOffset : Prop :=
  ∀ (tag : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (tail : OTerm α),
    D B Γ (ltF (successorCount (tag + tag + 1) tail) (suc (rawCons (numeral tag) tail)))

def OpenSuccessorCountWeak : Prop :=
  ∀ (count : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (a b : OTerm α),
    D B Γ (ltF a (suc b)) →
    D B Γ (ltF (successorCount count a) (suc (successorCount count b)))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextTagOffsetTargetsV1
