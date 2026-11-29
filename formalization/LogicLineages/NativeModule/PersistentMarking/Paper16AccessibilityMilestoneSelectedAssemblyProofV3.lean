module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedAssemblyTargetsV3

/-! Frozen helper target 823e6b99251254c30c930f4ad65f11cfba584c2543fdd08bf67e4af799747db3.
This proof never unfolds a concrete stack or machine. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedAssemblyProofV3
open Paper16AccessibilityMilestoneSelectedAssemblyTargetsV3

theorem exact_AssembleRows : AssembleRows := by
  intro S K W A L₀ U c P Q N bt boundCode depth stack rank bags access ordered bound lam shapeLaw beta push rows
  exact {
    boundRecognizer := boundCode
    depthZero := depth.depthZero
    depthTotal := depth.depthTotal
    shape := shapeLaw
    instFree := stack.instFree
    instBottom := stack.instBottom
    instApplication := rows.instApplication
    instLambda := rows.instLambda
    pushBound := push
    instEmpty := stack.instEmpty
    emptyBound := stack.emptyBound
    boundStep := by
      simpa only [boundCode, Paper16AccessibilityMilestoneBoundStepTargetsV2.BoundStep] using bound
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
    outcomeTarget := beta.outcomeTarget
    targetOutcome := beta.targetOutcome
    targetTyped := beta.targetTyped
    variableTarget := rows.variableTarget
    lambdaStep := lam
    variableInstanceStep := rows.variableInstanceStep
    instanceStep := rows.instanceStep
  }

#print axioms exact_AssembleRows
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedAssemblyProofV3
