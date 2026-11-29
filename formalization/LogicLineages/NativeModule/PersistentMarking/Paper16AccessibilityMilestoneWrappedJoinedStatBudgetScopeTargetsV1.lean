module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFuelOpenTargetsV1

/-! Original executable bounds for one positive Stat replay, all at the
same cap, actual context and finite type bound. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1 (addressCapTerm insertionCapTerm)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (wrappedWitnessProgram statPathFuel)

structure StatBudgetReports (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (cap ctx typeCap W pathFuel keys rows : OTerm α) : Prop where
  wrapped : D B Γ (unary wrappedWitnessProgram W cap)
  path : D B Γ (unary statPathFuel pathFuel cap)
  keyBound : D B Γ (programGraph statRepeat keys ![cap,addressCapTerm cap ctx typeCap])
  rowBound : D B Γ (programGraph statRepeat rows ![cap,insertionCapTerm cap ctx typeCap pathFuel])

def OpenStatBudgetReports : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (cap ctx typeCap : OTerm α) (goal : Formula α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (W pathFuel keys rows : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      StatBudgetReports B Δ (cap.relabel j) (ctx.relabel j) (typeCap.relabel j) W pathFuel keys rows →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeTargetsV1
