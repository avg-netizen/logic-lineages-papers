module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeTargetsV2

/-! Exact bounded root words for the fixed empty-payload rules
and for the actual Mark slot. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextLeafFuelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalCoverSelectedValidityTargets (headersAt layout)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload)

def OpenContextHeaderMin : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q : OTerm α),
    D B Γ (headersAt layout q) → D B Γ (ltF (numeral 1) q)

def OpenContextEmptyLeafFuel : Prop :=
  ∀ (tag : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (incoming n cap bound : OTerm α),
    tag ≤ 7 → D B Γ (ltF (numeral 2) (suc cap)) →
    D B Γ (eqn incoming (rootWitnessTerm (rawCons (numeral tag) z))) →
    D B Γ (programGraph wrappedFuelLoop bound ![n,cap]) → D B Γ (ltF incoming (suc bound))

def OpenContextMarkLeafFuel : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (incoming stamp n cap bound : OTerm α),
    D B Γ (ltF stamp (suc cap)) → D B Γ (eqn incoming (rootWitnessTerm (markPayload stamp))) →
    D B Γ (programGraph wrappedFuelLoop bound ![n,cap]) → D B Γ (ltF incoming (suc bound))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextLeafFuelTargetsV1
