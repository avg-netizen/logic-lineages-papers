module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsDirectReplayTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareReplayTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted multisetEarlier)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2 (canonicalBaseStep)
open Paper16AccessibilityMilestoneConstructorRuleRowsDirectReplayTargetsV1 (OpenPositiveImplication)

def OpenMultisetEarlierReplay : Prop :=
  ∀ (old new : Program 3) (i : Program 1) (count fuel : Program 2) (bag : Program 1),
    OpenPositiveImplication old new →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (y x : OTerm α),
      D B Γ (Accepted (multisetEarlier (dCore i old count) bag fuel) y x) →
      D B Γ (Accepted (multisetEarlier (dCore i new count) bag fuel) y x)

def OpenCanonicalBaseReplay : Prop :=
  ∀ (old new : Program 3) (i : Program 1) (count fuel : Program 2) (slot : Program 3)
    (types : List Nat) (Q : ConstructorPrograms),
    OpenPositiveImplication old new →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (y x : OTerm α),
      D B Γ (Accepted (canonicalBaseStep (dCore i old count) i slot types Q fuel) y x) →
      D B Γ (Accepted (canonicalBaseStep (dCore i new count) i slot types Q fuel) y x)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCompareReplayTargetsV1
