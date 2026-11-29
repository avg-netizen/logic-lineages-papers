module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotEdgeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotGraphClassProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1

/-! Actual same-tuple constructor class transport from the physical parent
edge and original positive filtered least. Frozen target877f41047267cb313816e0224dac790fb1604e7b3dd48b62e027e0edc68c2ec1. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel suc)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassTargetsV2 (SlotObservationStepAt)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotEdgeProofV1 (exact_OpenActualConstructorSlotEdge)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotGraphClassProofV1 (exact_SlotGraphClassTransport)
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1 (exact_OpenJoinedStructuralFilteredLeast)

set_option maxHeartbeats 800000 in
theorem exact_OpenActualConstructorSlotClass : OpenActualConstructorSlotClass := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base E L cv i U
    decl headers B α Γ numbered extras ctx parentTy head writtenTy stamp fixed front tail childTy
    seed chosen args args' selected parent moved source chosenClass first second original
  have step : SlotObservationStepAt E Q L B Γ numbered extras
      ctx childTy parentTy head writtenTy stamp fixed front tail (suc selected) := by
    intro β j Δ x y fromArgs toArgs keep fromParent toParent child p q typed held
    simp only [sucRelabel] at held ⊢
    have lifted := exact_OpenActualConstructorSlotEdge S K F Decl DA R TV HV fallback decl headers B β Δ
      numbered extras (ctx.relabel j) (parentTy.relabel j) (head.relabel j) (writtenTy.relabel j)
      (stamp.relabel j) (fixed.relabel j) (front.relabel j) (tail.relabel j) (childTy.relabel j)
      x y fromArgs toArgs typed child p q
    have same := exact_OpenJoinedStructuralFilteredLeast s Pex base Tg V TV fallback B β Δ
      (ctx.relabel j) (parentTy.relabel j) fromParent toParent (selected.relabel j) lifted.2 held
    exact ⟨lifted.1,same⟩
  exact exact_SlotGraphClassTransport C E s Q L B α Γ numbered extras
    ctx childTy parentTy head writtenTy stamp fixed front tail seed chosen (suc selected) args args'
    step source first original chosenClass second

#print axioms exact_OpenActualConstructorSlotClass
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassProofV1
