module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1

/-! Compare the original sparse list bound with the original lambda
witness bound at the same open count and exactly the same cap. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextRepackFuelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1 (entriesBelow)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)

def OpenContextRepeatFuel : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (count cap repeated bound : OTerm α),
    D B Γ (programGraph statRepeat repeated ![count,cap]) →
    D B Γ (programGraph wrappedFuelLoop bound ![count,cap]) →
    D B Γ (ltF repeated (suc bound))

def OpenContextRepackFuel : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (code count cap raw bound : OTerm α),
    D B Γ (entriesBelow code cap) → D B Γ (unary poolLength count code) →
    D B Γ (repackGraph raw code) → D B Γ (programGraph wrappedFuelLoop bound ![count,cap]) →
    D B Γ (ltF raw (suc bound))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextRepackFuelTargetsV1
