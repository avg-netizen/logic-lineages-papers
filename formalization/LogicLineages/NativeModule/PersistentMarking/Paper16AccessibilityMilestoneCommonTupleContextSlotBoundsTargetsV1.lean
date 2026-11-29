module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof
/-! The actual moving constructor field is smaller than its physical parent.
No bound on the raw witness is inferred. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextSlotBoundsTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)

def OpenContextSlotRawBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (numbered extra : Bool)
    (raw head written stamp fixed moving cap : OTerm α),
    D B Γ (eqn raw (slotParent numbered extra head written stamp fixed moving)) →
    D B Γ (ltF raw cap) → D B Γ (ltF moving raw) ∧ D B Γ (ltF moving cap)
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextSlotBoundsTargetsV1
