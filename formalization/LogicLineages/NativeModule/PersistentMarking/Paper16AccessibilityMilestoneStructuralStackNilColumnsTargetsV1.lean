module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1

/-! Exact empty argument and invalid term rows from the physical bases. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackNilColumnsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (termGuard argsGuard)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annArgs annType)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def OpenNilColumns : Prop :=
  ∀ (F D Ann Ty Head Arrow : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)),
    G B Γ (annType F D) z ![z] ∧ G B Γ (annArgs F D) z ![z] ∧
    G B Γ (termGuard Ann Ty Head Arrow) z ![z] ∧ G B Γ (argsGuard Ann Ty Head Arrow) (suc z) ![z]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackNilColumnsTargetsV1
