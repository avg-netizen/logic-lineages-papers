module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsTargetsV7
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedAccessProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneOpenRowsProofV2

/-! Shared typed slot selector in all three constructor coordinate programs.
Frozen target SHA-256
429b03cd59cb1fc0db625ae0429003d9c251a3b28f0b90ce1cf07b438f7852da.
The nine residual fields are unchanged. Source slot calibration still belongs
to the actual chosen slotGuard; no such calibration follows from this generic join. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV7

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV7
open Paper16AccessibilityMilestoneRawDepthProofV3 (exact_RawStackDepthRows)
open Paper16AccessibilityMilestoneStructuralStackProofV2 (exact_ConcreteStackBoundaryRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesProofV1 (exact_ConstructorRankLabelRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1 (exact_ConstructorBagTotalRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedAccessProofV1 (exact_ConstructorBagAccessRowsAt)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderProofV2 (exact_ConstructorBelowRows)
open Paper16AccessibilityMilestoneBetaTargetProgramProofV3 (exact_BetaTargetTyped)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead headRankBound)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open NumberedWindowArithmeticTyCode (encodeTy)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (betaProgram)
open Paper16AccessibilityMilestoneOpenRowsProofV2 (exact_AllTermsFromOpenRows)

attribute [local irreducible] programGraph

theorem exact_SelectedOpenRows : SelectedOpenRows := by
  intro S K W A L₀ U c slotGuard core baseFuel extrasFuel guard joined typing bound lam shapeLaw outcome rows
  let slotLeast := selectedSlotLeast A slotGuard
  let P := selectedStack A slotGuard core
  let Q := selectedOrderedConstructors A slotGuard baseFuel extrasFuel
  have depth := exact_RawStackDepthRows S K W A P rfl c
  have stack := exact_ConcreteStackBoundaryRows S K W A c core constructorHead
    (constructorArgument A.scalar slotLeast (K.map encodeTy))
  have rank := exact_ConstructorRankLabelRows S K W A P Q rfl rfl rfl rfl c
  have bags := exact_ConstructorBagTotalRows S K W A P Q c
  have access := exact_ConstructorBagAccessRowsAt S K W A L₀ slotLeast U c P Q
    guard joined typing rfl rfl rfl
  have ordered := exact_ConstructorBelowRows S K W A c P Q (headRankBound S K)
    baseFuel extrasFuel rank rfl rfl rfl
  have beta := exact_BetaTargetTyped A L₀ U c typing joined
  exact {
    boundRecognizer := rfl
    depthZero := depth.depthZero
    depthTotal := depth.depthTotal
    shape := shapeLaw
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
    belowFinite := ordered.belowFinite
    belowOmega := ordered.belowOmega
    constructorStep := rows.constructorStep
    outcomeTarget := rows.outcomeTarget
    targetOutcome := outcome
    targetTyped := beta
    variableTarget := rows.variableTarget
    lambdaStep := lam
    variableInstanceStep := rows.variableInstanceStep
    instanceStep := rows.instanceStep
  }

theorem exact_SelectedAllTerms : SelectedAllTerms := by
  intro S K W A L₀ U c slotGuard core baseFuel extrasFuel closed guard joined typing bound lam general
    shapeLaw outcome allTerms rows
  exact exact_AllTermsFromOpenRows S K W A L₀ U c closed guard joined general allTerms
    (selectedStack A slotGuard core) (selectedOrderedConstructors A slotGuard baseFuel extrasFuel)
    (headRankBound S K) (betaProgram A U)
    (exact_SelectedOpenRows S K W A L₀ U c slotGuard core baseFuel extrasFuel
      guard joined typing bound lam shapeLaw outcome rows)

#print axioms exact_SelectedOpenRows
#print axioms exact_SelectedAllTerms

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV7
