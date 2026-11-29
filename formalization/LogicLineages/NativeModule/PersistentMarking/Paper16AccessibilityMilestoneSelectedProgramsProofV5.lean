module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsTargetsV5
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV4
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneOpenRowsProofV2

/-! Join the already checked literal beta-target/outcome bridge at the same A.
Frozen target SHA-256
90aee1bbf8f5395b2d4fabbb982a34fbe762da9fc30373dffab9c55f93f16bd2.
The generic theorem retains the bridge as an explicit input. The concrete finite
selection theorem must supply it on its own selected window. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV5

open Paper16AccessibilityMilestoneSelectedProgramsTargetsV5
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRankBound)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (betaProgram)
open Paper16AccessibilityMilestoneOpenRowsProofV2 (exact_AllTermsFromOpenRows)

theorem exact_SelectedOpenRows : SelectedOpenRows := by
  intro S K W A L₀ U c core baseFuel extrasFuel guard joined typing bound lam outcome rows
  apply Paper16AccessibilityMilestoneSelectedProgramsProofV4.exact_SelectedOpenRows
    S K W A L₀ U c core baseFuel extrasFuel guard joined typing bound lam
  exact {
    shape := rows.shape
    instApplication := rows.instApplication
    instLambda := rows.instLambda
    pushBound := rows.pushBound
    instHead := rows.instHead
    constructorStep := rows.constructorStep
    outcomeTarget := rows.outcomeTarget
    targetOutcome := outcome
    variableTarget := rows.variableTarget
    variableInstanceStep := rows.variableInstanceStep
    instanceStep := rows.instanceStep
  }

theorem exact_SelectedAllTerms : SelectedAllTerms := by
  intro S K W A L₀ U c core baseFuel extrasFuel closed guard joined typing bound lam general
    outcome allTerms rows
  exact exact_AllTermsFromOpenRows S K W A L₀ U c closed guard joined general allTerms
    (selectedStack A core) (selectedOrderedConstructors A baseFuel extrasFuel)
    (headRankBound S K) (betaProgram A U)
    (exact_SelectedOpenRows S K W A L₀ U c core baseFuel extrasFuel
      guard joined typing bound lam outcome rows)

#print axioms exact_SelectedOpenRows
#print axioms exact_SelectedAllTerms

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV5
