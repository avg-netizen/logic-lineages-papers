module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSelectedOlderRunsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackScalarFrameProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNormalizedAuxSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictMeasuredScratchProof

/-! The physical selected argument has its actual raw field and syntax guard.
Frozen target SHA-256 `f659ce61a4f1ae3ef21603fd2632b6df6f0c5c17c5d76256b7439df25948db38`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLiveFrameAddressProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsProofV1 (exact_CoveredMemoWindowReports)
open Paper16AccessibilityMilestoneStructuralStackScalarFrameProofV1 (exact_FiniteScalarFrameCases)
open Paper16AccessibilityMilestoneStructuralStackSelectedOlderRunsTargetsV1

theorem exact_LiveFrameAddress : LiveFrameAddress := by
  intro s base T V TV M cv L codes B α Γ address goal Q scalar Va held use
  apply exact_FiniteScalarFrameCases cv TV Q L codes B α Γ address goal held
  intro β j Δ ctx ty raw keep _ report _ _ window _
  obtain ⟨slots⟩ := report
  let C := measuredStrictCover V TV M
  have memo := ((exact_OpenJoinedAuxiliaryWindow s base T V TV M ctx ty raw).mp window).2
  have known := (exact_CoveredMemoWindowReports C s base T Va B β Δ ctx ty raw memo).2
  exact use β j Δ raw keep ⟨Derivation.conjunctionRight
    (Derivation.conjunctionRight (Derivation.conjunctionRight slots))⟩ known

#print axioms exact_LiveFrameAddress

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLiveFrameAddressProofV1
