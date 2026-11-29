module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsTargetsV4
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneOpenRowsProofV2

/-! Concrete lexicographic comparison supplies two further exact OpenRows fields.
Frozen target SHA-256
395bb30fa542bf11e0ecca19a424d3957402c141388f90c10c1a2034129e91e8.
This uses only soundness of the bounded checking scan; source certificate coverage
is still required in the constructorStep field. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV4

open Paper16AccessibilityMilestoneSelectedProgramsTargetsV4
open Paper16AccessibilityMilestoneConstructorCoordinatesProofV1 (exact_ConstructorRankLabelRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderProofV2 (exact_ConstructorBelowRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRankBound)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (betaProgram)
open Paper16AccessibilityMilestoneOpenRowsProofV2 (exact_AllTermsFromOpenRows)

theorem exact_SelectedOpenRows : SelectedOpenRows := by
  intro S K W A L₀ U c core baseFuel extrasFuel guard joined typing bound lam rows
  let P := selectedStack A core
  let Q := selectedOrderedConstructors A baseFuel extrasFuel
  have rank := exact_ConstructorRankLabelRows S K W A P Q rfl rfl rfl rfl c
  have ordered := exact_ConstructorBelowRows S K W A c P Q (headRankBound S K)
    baseFuel extrasFuel rank rfl rfl rfl
  apply Paper16AccessibilityMilestoneSelectedProgramsProofV2.exact_SelectedOpenRows
    S K W A L₀ U c core Q.below guard joined typing bound lam
  exact {
    shape := rows.shape
    instApplication := rows.instApplication
    instLambda := rows.instLambda
    pushBound := rows.pushBound
    instHead := rows.instHead
    belowFinite := ordered.belowFinite
    belowOmega := ordered.belowOmega
    constructorStep := rows.constructorStep
    outcomeTarget := rows.outcomeTarget
    targetOutcome := rows.targetOutcome
    variableTarget := rows.variableTarget
    variableInstanceStep := rows.variableInstanceStep
    instanceStep := rows.instanceStep
  }

theorem exact_SelectedAllTerms : SelectedAllTerms := by
  intro S K W A L₀ U c core baseFuel extrasFuel closed guard joined typing bound lam general allTerms rows
  exact exact_AllTermsFromOpenRows S K W A L₀ U c closed guard joined general allTerms
    (selectedStack A core) (selectedOrderedConstructors A baseFuel extrasFuel)
    (headRankBound S K) (betaProgram A U)
    (exact_SelectedOpenRows S K W A L₀ U c core baseFuel extrasFuel
      guard joined typing bound lam rows)

#print axioms exact_SelectedOpenRows
#print axioms exact_SelectedAllTerms

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV4
