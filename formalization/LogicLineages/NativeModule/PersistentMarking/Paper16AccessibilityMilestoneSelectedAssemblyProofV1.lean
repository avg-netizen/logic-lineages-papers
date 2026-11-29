module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedAssemblyTargetsV1

/-! Frozen helper target d49398086ac62cc122c2db7719621ae599723bb83972113f1404a6a20497c120.
This proof never unfolds a concrete stack or machine. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedAssemblyProofV1
open Paper16AccessibilityMilestoneSelectedAssemblyTargetsV1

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
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedAssemblyProofV1
