module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelBoundTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedBoundedCountdownTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedMarkTargetsV2

/-! Pay the exact relative-scope witness budget used by the actual Stat
bounded paths, from the original executable wrapper fuel and physical source. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelScopeTargetsV2
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (wrappedWitnessProgram)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatWrappedBoundedCountdownTargetsV2 (LowerWitnessBoundInScope)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedMarkTargetsV2 (MarkWitnessBoundInScope)

def OpenStatLowerWitnessFuelScope : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (binders leaf raw cap fuel : OTerm α),
    D B Γ (statLambdaWrapGraph raw binders leaf) → D B Γ (ltF raw (suc cap)) →
    D B Γ (unary wrappedWitnessProgram fuel cap) → LowerWitnessBoundInScope B Γ binders fuel
def OpenStatMarkWitnessFuelScope : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (binders leaf raw stamp cap fuel : OTerm α),
    D B Γ (statLambdaWrapGraph raw binders leaf) → D B Γ (ltF raw (suc cap)) →
    D B Γ (ltF stamp (suc (suc cap))) → D B Γ (unary wrappedWitnessProgram fuel cap) →
    MarkWitnessBoundInScope B Γ binders stamp fuel
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelScopeTargetsV2
