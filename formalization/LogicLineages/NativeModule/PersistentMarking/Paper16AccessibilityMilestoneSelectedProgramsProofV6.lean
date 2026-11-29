module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsTargetsV6
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV5
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneOpenRowsProofV2

/-! Generic nine-field join after supplying the actual structural shape row.
Frozen target SHA-256
811523e0cf7cd6d6f4c115cde9b70d2c5594230798324b940db8c2ee35164617.
The shape and target/outcome rows remain explicit inputs here; the concrete
finite selection must supply them at the same A. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV6

open Paper16AccessibilityMilestoneSelectedProgramsTargetsV6
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRankBound)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (betaProgram)
open Paper16AccessibilityMilestoneOpenRowsProofV2 (exact_AllTermsFromOpenRows)

theorem exact_SelectedOpenRows : SelectedOpenRows := by
  intro S K W A L₀ U c core baseFuel extrasFuel guard joined typing bound lam shapeLaw outcome rows
  apply Paper16AccessibilityMilestoneSelectedProgramsProofV5.exact_SelectedOpenRows
    S K W A L₀ U c core baseFuel extrasFuel guard joined typing bound lam outcome
  exact {
    shape := shapeLaw
    instApplication := rows.instApplication
    instLambda := rows.instLambda
    pushBound := rows.pushBound
    instHead := rows.instHead
    constructorStep := rows.constructorStep
    outcomeTarget := rows.outcomeTarget
    variableTarget := rows.variableTarget
    variableInstanceStep := rows.variableInstanceStep
    instanceStep := rows.instanceStep
  }

theorem exact_SelectedAllTerms : SelectedAllTerms := by
  intro S K W A L₀ U c core baseFuel extrasFuel closed guard joined typing bound lam general
    shapeLaw outcome allTerms rows
  exact exact_AllTermsFromOpenRows S K W A L₀ U c closed guard joined general allTerms
    (selectedStack A core) (selectedOrderedConstructors A baseFuel extrasFuel)
    (headRankBound S K) (betaProgram A U)
    (exact_SelectedOpenRows S K W A L₀ U c core baseFuel extrasFuel
      guard joined typing bound lam shapeLaw outcome rows)

#print axioms exact_SelectedOpenRows
#print axioms exact_SelectedAllTerms

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV6
