module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBagCasesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeDenseArgsMeasureTargetsV3

/-! Physical measure invariance of the permitted base-argument permutation. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeRawBagMeasureTargetsV3

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualArgsMeasure)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2 (rawExchangeBag)

def OpenRawBagMeasureInvariant : Prop :=
  ∀ (fallback : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b m n : OTerm α),
    D B Γ (programGraph rawExchangeBag (suc z) ![a,b]) →
    D B Γ (unary (actualArgsMeasure fallback) m a) →
    D B Γ (unary (actualArgsMeasure fallback) n b) →
    D B Γ (eqn m n)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeRawBagMeasureTargetsV3
