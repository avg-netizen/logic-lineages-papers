module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatPartitionFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatReplayPayloadTargetsV1

/-! Fit the exact newly repacked Stat root witness into the original
wrapped-witness budget. Each part retains its actual count and sparse repack. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatWitnessFuelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneSharedExchangeContextStatPartitionFuelTargetsV1 (StatPartFuel)
open Paper16AccessibilityMilestoneSharedExchangeStatReplayPayloadTargetsV1 (statReplayPayload)

def OpenContextStatWitnessFuel : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ks rs ads nk nr na kept removed added n cap bound : OTerm α),
    StatPartFuel B Γ ks nk kept n cap → StatPartFuel B Γ rs nr removed n cap →
    StatPartFuel B Γ ads na added n cap →
    D B Γ (unary poolLength nk ks) → D B Γ (unary poolLength nr rs) →
    D B Γ (unary poolLength na ads) →
    D B Γ (ltF (numeral 4) (suc cap)) →
    D B Γ (programGraph wrappedFuelLoop bound ![n,cap]) →
    D B Γ (ltF (rootWitnessTerm (statReplayPayload kept removed added)) (suc bound))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatWitnessFuelTargetsV1
