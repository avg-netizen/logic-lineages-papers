module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatOwnSingletonTargetsV1

/-! A physically nonempty binder list makes the original actual witness
a nonroot witness on the original raw tape. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessNonrootTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1 (statWitnessWrapGraph)

def OpenStatWitnessNonroot : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binders d tail w leaf q r : OTerm α),
    D B Γ (consGraph binders d tail) →
    D B Γ (statWitnessWrapGraph w binders leaf) →
    D B Γ (programGraph rootTest z ![q,w,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessNonrootTargetsV1
