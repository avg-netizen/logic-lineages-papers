module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedSyntaxProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target 9827cead. Induct in the original object calculus on
the positive difference less one. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedPositiveProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalTagArithmeticSyntaxProof (emb z)
open ID1Completion.InternalTagArithmeticSupportProof (natInduction)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedRowsProofV1 (baseRow succRow)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedSyntaxProofV1 (motive motiveAt atUse)

theorem exact_OpenStatBoundedPositiveCountdown : OpenStatBoundedPositiveCountdown := by
  intro observer raw L B α Γ c t f u bs es low extra src dst H choose one start last
  let P := motive observer raw L c t f u bs es low dst H
  have zero := baseRow observer raw L c t f u bs es low dst H one last
  rw [← motiveAt observer raw L c t f u bs es low dst H z] at zero
  obtain ⟨base⟩ := zero
  obtain ⟨step⟩ := succRow observer raw L c t f u bs es low dst H choose one
  have result := Derivation.universalElimination (emb extra) (natInduction P base step)
  rw [motiveAt] at result
  exact atUse observer raw L c t f u bs es low extra src dst H ⟨result⟩ start

#print axioms exact_OpenStatBoundedPositiveCountdown

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedPositiveProofV1
