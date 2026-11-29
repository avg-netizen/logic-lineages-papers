module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextTagOffsetTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1

/-! Actual sparse partitions for a Stat child witness. Each original
physical count leaves eight steps to pack the fixed Stat witness fields. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatPartitionFuelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1 (entriesBelow)
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1 (successorCount)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1 (PhysicalStatShape)

structure StatPartFuel (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (code count raw n cap : OTerm α) : Prop where
  leavesPackingSteps : D B Γ (ltF (successorCount 8 count) (suc n))
  entries : D B Γ (entriesBelow code cap)
  repack : D B Γ (repackGraph raw code)

def OpenContextStatPartitionFuel : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q payload r f ann label base extras g target part kept removed added
      source destination ks rs ads left right ns nt nk nr na n cap : OTerm α),
    PhysicalStatShape B Γ q payload r f ann label base extras g target part kept removed added →
    PhysicalStatBagReads B Γ base target kept removed added source destination ks rs ads left right →
    PhysicalStatBags B Γ source destination rs left right →
    D B Γ (unary parser (suc ks) kept) → D B Γ (unary parser (suc rs) removed) →
    D B Γ (unary parser (suc ads) added) →
    D B Γ (unary poolLength ns source) → D B Γ (unary poolLength nt destination) →
    D B Γ (unary poolLength nk ks) → D B Γ (unary poolLength nr rs) →
    D B Γ (unary poolLength na ads) →
    D B Γ (ltF q (suc n)) → D B Γ (ltF r (suc n)) → D B Γ (ltF n (suc cap)) →
    StatPartFuel B Γ ks nk kept n cap ∧ StatPartFuel B Γ rs nr removed n cap ∧
      StatPartFuel B Γ ads na added n cap

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatPartitionFuelTargetsV1
