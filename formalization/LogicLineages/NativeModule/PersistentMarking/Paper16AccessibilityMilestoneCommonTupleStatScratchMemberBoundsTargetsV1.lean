module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDenseBoundsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipTargets

/-! The original scratch member graph entails a strict arithmetic code bound,
with arbitrary object terms, original body, and original free hypotheses. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatScratchMemberBoundsTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)

def OpenScratchMemberBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (code key : OTerm α),
    D B Γ (memberGraph code key) → D B Γ (ltF key code)
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatScratchMemberBoundsTargetsV1
