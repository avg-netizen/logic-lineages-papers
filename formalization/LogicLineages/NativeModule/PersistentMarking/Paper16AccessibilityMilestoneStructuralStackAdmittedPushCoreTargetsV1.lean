module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedCasesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1

/-! Pop the checked environment across the actual validated push. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushCoreTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedFrameCore)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameInstanceCore)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackInstance)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1 (validatedPush)

def AdmittedOlderInstance : Prop :=
  ∀ (scalar cv : Program 1) (least : Program 3) (seed : Program 2)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ty arg e s q pred r : OTerm α),
    let Old := stackInstance scalar (frameInstanceCore least (cursorSeed seed))
    let New := stackInstance scalar (admittedFrameCore scalar least seed)
    G B Γ (validatedPush scalar cv) (suc z) ![ty,arg,e,s] →
    G B Γ New (suc z) ![s,q,r] →
    G B Γ Old (suc z) ![e,pred,r] →
    G B Γ New (suc z) ![e,pred,r]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushCoreTargetsV1
