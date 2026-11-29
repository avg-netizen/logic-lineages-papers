module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredCoverTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredNamedTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverSelectedGrammarAuxScratchMeasuredTargets (chosenMeasure)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)

/-- Both original variable headers use the physical index as their width
in the installed selected cover. -/
def ChosenMeasureNamed : Prop :=
  ∀ (F : Program 1) (bound : Bool) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty index m : OTerm α),
    let raw := namedTerm bound.toNat ty index
    D B Γ (unary (actualTermMeasure F) m raw) →
    D B Γ (unary (chosenMeasure (namedMeasureBase (actualTermMeasure F))) m raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesMeasuredNamedTargetsV1
