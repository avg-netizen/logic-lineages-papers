module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextTagOffsetTargetsV1

/-! A genuine sparse node field, or a value bounded by its field spine,
has the space for its actual witness-frame packing. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFieldFuelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1 (successorCount)

def OpenContextSpineField : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (fields : List (OTerm α))
    (field : OTerm α), field ∈ fields → D B Γ (ltF field (packedBody fields))

def OpenContextSpineBudget : Prop :=
  ∀ (tag steps : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (fields : List (OTerm α)) (field raw n : OTerm α),
    steps ≤ tag+tag+1 →
    D B Γ (eqn raw (rawCons (numeral tag) (packedBody fields))) →
    D B Γ (ltF field (suc (packedBody fields))) → D B Γ (ltF raw (suc n)) →
    D B Γ (ltF (successorCount steps field) (suc n))

def OpenContextNodeTagBound : Prop :=
  ∀ (tag : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (fields : List (OTerm α)) (raw n : OTerm α),
    D B Γ (eqn raw (rawCons (numeral tag) (packedBody fields))) →
    D B Γ (ltF raw (suc n)) → D B Γ (ltF (numeral tag) (suc n))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFieldFuelTargetsV1
