module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionTargetsV1
/-! Keep the original source body fixed while changing object-language scope. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionAtTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionTargetsV1

def ScopedRawMatrixStepAt (Va : Program 1) (C : Program 4) (Q M : Program 3)
    (raw : Program 5) (strict : Bool) (B : Positive (Fin 1)) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α)) (w : OTerm α) (v : Fin 12 → OTerm α),
    D B Γ (rawMatrixBelow Va C Q M raw strict w) →
    D B Γ (rawMatrixBefore Va C Q M raw strict w v) →
    D B Γ (rawMatrixOutput strict raw (v 5) (v 6) (v 9) (v 10))
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionAtTargetsV1
