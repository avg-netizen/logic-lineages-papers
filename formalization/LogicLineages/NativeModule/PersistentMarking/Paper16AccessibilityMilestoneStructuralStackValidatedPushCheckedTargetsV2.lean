module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushPrimitiveProofV1

/-! Small compilation boundary for exactly the original four positive push
checks. This factors the existing proof without modifying its interface. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushCheckedTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1 (validatedPush)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushPrimitiveProofV1 (Checks)

def CheckedPushAssembly : Prop :=
  ∀ (scalar cv : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (xs : Fin 4 → OTerm α),
    Checks B Γ scalar cv xs → G B Γ (validatedPush scalar cv) (suc z) xs

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushCheckedTargetsV2
