module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushCheckedTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushCheckedProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (framePush frameOn)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1
open Paper16AccessibilityMilestoneStructuralStackValidatedPushPrimitiveProofV1 (Checks)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushCheckedTargetsV1

attribute [local irreducible] programGraph framePush frameOn

theorem exact_CheckedPushAssembly : CheckedPushAssembly := by
  intro scalar cv B α Γ xs held
  have context : G B Γ (conjunction previousFrameCheck (previousContextCheck cv)) (suc z) xs :=
    conjunctionAccept previousFrameCheck (previousContextCheck cv) xs held.form held.ctx
  have argument : G B Γ (conjunction (frameOn scalar 1)
      (conjunction previousFrameCheck (previousContextCheck cv))) (suc z) xs :=
    conjunctionAccept (frameOn scalar 1) (conjunction previousFrameCheck (previousContextCheck cv)) xs held.arg context
  exact conjunctionAccept framePush (conjunction (frameOn scalar 1)
    (conjunction previousFrameCheck (previousContextCheck cv))) xs held.raw argument

#print axioms exact_CheckedPushAssembly

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushCheckedProofV1
