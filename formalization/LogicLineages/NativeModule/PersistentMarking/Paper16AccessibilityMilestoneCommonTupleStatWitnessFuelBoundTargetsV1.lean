module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessSizeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPrefixCodeBoundsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessBaseBoundsTargetsV1

/-! Actual original wrapper-fuel bounds on the exact constructed Mark/Lower
witness, with physical source prefix and original executable fuel retained. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelBoundTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload lowerPayload)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (wrappedWitnessProgram)
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1 (statWitnessWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)

def OpenStatWitnessFuelBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (binders leaf raw cap cert out fuel : OTerm α),
    D B Γ (ltF cert (suc (rootWitnessTerm (markPayload (suc cap))))) →
    D B Γ (statWitnessWrapGraph out binders cert) → D B Γ (statLambdaWrapGraph raw binders leaf) →
    D B Γ (ltF raw (suc cap)) → D B Γ (unary wrappedWitnessProgram fuel cap) →
    D B Γ (ltF out (suc fuel))
def OpenStatLowerWitnessFuelBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (binders leaf raw cap out fuel : OTerm α),
    D B Γ (statWitnessWrapGraph out binders (rootWitnessTerm lowerPayload)) →
    D B Γ (statLambdaWrapGraph raw binders leaf) → D B Γ (ltF raw (suc cap)) →
    D B Γ (unary wrappedWitnessProgram fuel cap) → D B Γ (ltF out (suc fuel))
def OpenStatMarkWitnessFuelBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (binders leaf raw stamp cap out fuel : OTerm α),
    D B Γ (statWitnessWrapGraph out binders (rootWitnessTerm (markPayload stamp))) →
    D B Γ (statLambdaWrapGraph raw binders leaf) → D B Γ (ltF raw (suc cap)) →
    D B Γ (ltF stamp (suc (suc cap))) → D B Γ (unary wrappedWitnessProgram fuel cap) →
    D B Γ (ltF out (suc fuel))
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelBoundTargetsV1
