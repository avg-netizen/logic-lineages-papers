module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptance (branch constantZero)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalSparseAddressPositive (addressPositive)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsDirectReplayTargetsV1 (OpenPositiveImplication)
open Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayTargetsV1 (OpenRawImplication)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (statRaw)

def nonStatRaw (old : Program 5) : Program 5 :=
  branch (rawRootAt 4 1) old (constantZero 5)

def statChildPath (i cv tv : Program 1) (old : Program 5) (L : Program 3) : Program 3 :=
  addressPositive cv tv (rawWithTarget i cv tv (nonStatRaw old) L) L

def UpgradedNonStatRaw : Prop :=
  ∀ (cv tv : Program 1) (old test : Program 5),
    OpenRawImplication (nonStatRaw old) (statRaw cv tv test old)

def UpgradedStatChildPath : Prop :=
  ∀ (i cv tv : Program 1) (old test : Program 5) (L : Program 3),
    OpenPositiveImplication (statChildPath i cv tv old L)
      (addressPositive cv tv (rawWithTarget i cv tv (statRaw cv tv test old) L) L)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1
