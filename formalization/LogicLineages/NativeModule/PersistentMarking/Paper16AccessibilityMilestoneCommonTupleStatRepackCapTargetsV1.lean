module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV2

/-! Lift exact original per-list count bounds to the actual owner cap. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepackCapTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1 (entriesBelow)
open Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV2 (StatInsertListData)

def OpenBoundedRepackAtCap : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (code entryCap count raw total bound : OTerm α),
    D B Γ (entriesBelow code entryCap) → D B Γ (unary poolLength count code) →
    D B Γ (repackGraph raw code) → D B Γ (ltF count (suc total)) →
    D B Γ (programGraph statRepeat bound ![total,entryCap]) → D B Γ (ltF raw (suc bound))
def OpenInsertedListRawCap : Prop :=
  ∀ (path : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (added mapped removed rowCap rows raw count scan total bound : OTerm α),
    D B Γ (StatInsertListData path added mapped removed rowCap rows raw count scan) →
    D B Γ (ltF count (suc total)) → D B Γ (programGraph statRepeat bound ![total,rowCap]) →
    D B Γ (ltF raw (suc bound))
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepackCapTargetsV1
