module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageWindowTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSharedPoolProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsProofV1

/-! The actual selected address transports its window to the observed image via the same original least.
Frozen target SHA-256 `caf00fe0ff153ffc71e7aeac50cfc4dbd5591b7761fbe7faa435c0f218b4b461`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageWindowProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1 (exact_FilteredLeastProjection)
open Paper16AccessibilityMilestoneBetaTargetProgramSharedPoolProofV1 (exact_SeedWindowFromSelected)
open Paper16AccessibilityMilestoneStructuralStackAuxiliaryWindowsProofV1 (exact_JoinedAuxiliaryChildren)
open Paper16AccessibilityMilestoneStructuralStackImageWindowTargetsV1

theorem exact_ImageWindowFromSelected : ImageWindowFromSelected := by
  intro C W Base s ends B α Γ ctx ty raw selected reported valid
  exact exact_SeedWindowFromSelected C (recursiveTypedMemo Base) s W ends
    B α Γ ctx ty raw selected (exact_FilteredLeastProjection C Base s B α Γ ctx ty raw selected reported) valid

theorem exact_ImageAuxiliaryWindows : ImageAuxiliaryWindows := by
  intro s base T V TV M Base C Q ends B α Γ ctx cod dom fn arg selected reported valid
  have parent := exact_ImageWindowFromSelected C Q Base s ends B α Γ ctx cod
    (auxiliaryTerm dom cod fn arg) selected reported valid
  have children := exact_JoinedAuxiliaryChildren s base T V TV M B α Γ ctx dom cod fn arg parent
  exact ⟨children.1,children.2.1⟩

#print axioms exact_ImageWindowFromSelected
#print axioms exact_ImageAuxiliaryWindows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackImageWindowProofV1
