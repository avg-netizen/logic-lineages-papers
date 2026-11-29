module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaSuppliersTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBetaExistsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2

/-! Frozen target SHA-256 `cd45a902277cbcd8d699d3d83bd9787e788a3a30c39c3152141f7a574ec723b8`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaSuppliersProofV1

open ID1Completion.InternalControlGraph (programGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixPositiveProofV1 (exact_OpenInstalledMatrixPositive)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_UnitAuxSyntaxHeaders)
open Paper16AccessibilityMilestoneCommonTupleBetaExistsProofV1 (exact_OpenActualTypedBetaExists)
open Paper16AccessibilityMilestoneSharedExchangeStrictBetaColumnPairTargetsV1 (TypedBetaImageExistsAt TypedBetaImageMatrixAt)
open Paper16AccessibilityMilestoneSharedExchangeStrictBetaSuppliersTargetsV1

attribute [local irreducible] programGraph

set_option Elab.async false in
theorem exact_OpenActualBetaSuppliers : OpenActualBetaSuppliers := by
  intro S K F Decl DA R TV HV fallback s P V Va Q U M decl headers
  have existsImage : TypedBetaImageExistsAt Q U :=
    exact_OpenActualTypedBetaExists S K F Decl DA R TV HV fallback decl headers
  have headersVa := exact_UnitAuxSyntaxHeaders V TV headers
  have matrixAt : TypedBetaImageMatrixAt U M := by
    intro B α Γ input raw image held
    exact exact_OpenInstalledMatrixPositive Va (matrixShiftHit Va) headersVa B α Γ input raw image held
  exact And.intro existsImage matrixAt

#print axioms exact_OpenActualBetaSuppliers

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictBetaSuppliersProofV1
