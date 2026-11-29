module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedRowsProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedSyntaxProofV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target d170eb0d. Induct in the original object calculus on
the positive difference less one. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedPositiveProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalTagArithmeticSyntaxProof (emb z)
open ID1Completion.InternalTagArithmeticSupportProof (natInduction)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedRowsProofV2 (baseRow succRow)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedSyntaxProofV2 (motive motiveAt atUse)

theorem exact_OpenStatBoundedPositiveCountdown : OpenStatBoundedPositiveCountdown := by
  intro observer raw L B α Γ c t f u bs es low extra src dst top H choose one start within last
  let P := motive observer raw L c t f u bs es low dst top H
  have zero := baseRow observer raw L c t f u bs es low dst top H one last
  rw [← motiveAt observer raw L c t f u bs es low dst top H z] at zero
  obtain ⟨base⟩ := zero
  obtain ⟨step⟩ := succRow observer raw L c t f u bs es low dst top H choose one
  have result := Derivation.universalElimination (emb extra) (natInduction P base step)
  rw [motiveAt] at result
  exact atUse observer raw L c t f u bs es low extra src dst top H ⟨result⟩ start within

#print axioms exact_OpenStatBoundedPositiveCountdown

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedPositiveProofV2
