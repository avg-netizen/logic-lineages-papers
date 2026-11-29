module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatPartitionFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatReplayPayloadTargetsV1

/-! The exact physical Stat witness uses only the original positive
partitions, both actual endpoints, and the actual wrapped budget. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatPhysicalFuelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1 (PhysicalStatShape)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (PhysicalStatBagReads PhysicalStatBags)
open Paper16AccessibilityMilestoneSharedExchangeStatReplayPayloadTargetsV1 (statReplayPayload)

def OpenContextStatPhysicalFuel : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q payload r f ann label base extras g target part kept removed added
      source destination ks rs ads left right n cap bound : OTerm α),
    PhysicalStatShape B Γ q payload r f ann label base extras g target part kept removed added →
    PhysicalStatBagReads B Γ base target kept removed added source destination ks rs ads left right →
    PhysicalStatBags B Γ source destination rs left right →
    D B Γ (unary parser (suc ks) kept) → D B Γ (unary parser (suc rs) removed) →
    D B Γ (unary parser (suc ads) added) →
    D B Γ (ltF q (suc n)) → D B Γ (ltF r (suc n)) → D B Γ (ltF n (suc cap)) →
    D B Γ (programGraph wrappedFuelLoop bound ![n,cap]) →
    D B Γ (ltF (rootWitnessTerm (statReplayPayload kept removed added)) (suc bound))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatPhysicalFuelTargetsV1
