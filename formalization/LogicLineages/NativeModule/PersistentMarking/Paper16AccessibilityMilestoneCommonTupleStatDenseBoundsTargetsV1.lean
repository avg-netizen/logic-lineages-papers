module
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

/-! Strict bounds on both actual dense scratch cons coordinates. The dense
original pairing graph is distinct from the sparse certificate polynomial. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)

def OpenDenseConsBounds : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (n h t : OTerm α),
    D B Γ (consGraph n h t) → D B Γ (ltF h n ⊓ ltF t n)
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsTargetsV1
