module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectApplicationNumericTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedWindowAddressApplication (application)
open NumberedWindowInternalSparseApplicationFrontendTargets (ActualScalarCalibration)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainTargetsV1
  (selectRun selectResult)

/-- Run the original auxiliary application partial operation on the exact
selected function and the ordered canonical lower copies. -/
def addressedApplications (s : Settings) (f : Nat) : List Nat → Option Nat
  | [] => some f
  | u :: tail => (application s f u).bind (fun y => addressedApplications s y tail)

def SelectApplicationNumeric : Prop :=
  ∀ (s : Settings) (i : Program 1) (L : Program 3) (xs : List.Vector Nat 5)
    (fn : Program 5) (args : List (Ty × Program 5)) (result : Nat),
    ActualScalarCalibration s i → ActualLeastCalibration s L →
    addressedApplications s (evaluate fn xs) (args.map (fun p => evaluate p.2 xs)) = some result →
    evaluate (selectRun i L fn args) xs = 1 ∧ evaluate (selectResult L fn args) xs = result

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectApplicationNumericTargetsV1
