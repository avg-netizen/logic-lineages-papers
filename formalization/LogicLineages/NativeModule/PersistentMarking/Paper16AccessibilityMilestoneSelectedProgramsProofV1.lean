module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesAccessProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneOpenRowsProofV2

/-! Joining the concrete suppliers at one installed window. Frozen target SHA-256
4e738f9786c6f95619f96fea3de876fb08615e4a57fb9baa8b07bd8967a95ce5. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV1
open Paper16AccessibilityMilestoneRawDepthProofV3 (exact_RawStackDepthRows)
open Paper16AccessibilityMilestoneStructuralStackProofV2 (exact_ConcreteStackBoundaryRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesProofV1 (exact_ConstructorRankLabelRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1 (exact_ConstructorBagTotalRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesAccessProofV1 (exact_ConstructorBagAccessRows)
open Paper16AccessibilityMilestoneBetaTargetProgramProofV3 (exact_BetaTargetTyped)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead headRankBound)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open NumberedWindowArithmeticTyCode (encodeTy)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (betaProgram)
open Paper16AccessibilityMilestoneOpenRowsProofV2 (exact_AllTermsFromOpenRows)

attribute [local irreducible] programGraph

theorem exact_SelectedOpenRows : SelectedOpenRows := by
  intro S K W A L₀ U c core below guard joined typing bound lam rows
  let P := selectedStack A core
  let Q := selectedConstructors A below
  have depth := exact_RawStackDepthRows S K W A P rfl c
  have stack := exact_ConcreteStackBoundaryRows S K W A c core constructorHead
    (constructorArgument A.scalar A.least (K.map encodeTy))
  have rank := exact_ConstructorRankLabelRows S K W A P Q rfl rfl rfl rfl c
  have bags := exact_ConstructorBagTotalRows S K W A P Q c
  have access := exact_ConstructorBagAccessRows S K W A L₀ U c P Q guard joined typing rfl rfl rfl
  have beta := exact_BetaTargetTyped A L₀ U c typing joined
  exact {
    boundRecognizer := rfl
    depthZero := depth.depthZero
    depthTotal := depth.depthTotal
    shape := rows.shape
    instFree := stack.instFree
    instBottom := stack.instBottom
    instApplication := rows.instApplication
    instLambda := rows.instLambda
    pushBound := rows.pushBound
    instEmpty := stack.instEmpty
    emptyBound := stack.emptyBound
    boundStep := bound
    instHead := rows.instHead
    rankTotal := rank.rankTotal
    baseTotal := bags.baseTotal
    extrasTotal := bags.extrasTotal
    labelCases := rank.labelCases
    labelZero := rank.labelZero
    baseAccessible := access.baseAccessible
    extrasAccessible := access.extrasAccessible
    belowFinite := rows.belowFinite
    belowOmega := rows.belowOmega
    constructorStep := rows.constructorStep
    outcomeTarget := rows.outcomeTarget
    targetOutcome := rows.targetOutcome
    targetTyped := beta
    variableTarget := rows.variableTarget
    lambdaStep := lam
    variableInstanceStep := rows.variableInstanceStep
    instanceStep := rows.instanceStep
  }

theorem exact_SelectedAllTerms : SelectedAllTerms := by
  intro S K W A L₀ U c core below closed guard joined typing bound lam general allTerms rows
  exact exact_AllTermsFromOpenRows S K W A L₀ U c closed guard joined general allTerms
    (selectedStack A core) (selectedConstructors A below) (headRankBound S K) (betaProgram A U)
    (exact_SelectedOpenRows S K W A L₀ U c core below guard joined typing bound lam rows)

#print axioms exact_SelectedOpenRows
#print axioms exact_SelectedAllTerms

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV1
