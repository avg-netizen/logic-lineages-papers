module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1

/-! The actual physical witness wrap is bounded by the original wrapper
fuel loop at its actual dense binder code, an overestimate of its length. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessSizeTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1 (statWitnessWrapGraph)

def OpenStatWitnessSize : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (binders cap cert out bound : OTerm α),
    D B Γ (ltF cert (suc (rootWitnessTerm (markPayload (suc cap))))) →
    D B Γ (statWitnessWrapGraph out binders cert) →
    D B Γ (programGraph wrappedFuelLoop bound ![binders,cap]) → D B Γ (ltF out (suc bound))
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessSizeTargetsV1
