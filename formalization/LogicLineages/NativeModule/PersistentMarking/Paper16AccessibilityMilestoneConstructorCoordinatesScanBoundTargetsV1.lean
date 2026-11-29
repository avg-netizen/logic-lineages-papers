module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanBoundTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorCoordinatesScanTargetsV2 (scanGraph)

/-- A positive tagged scan report actually occurred strictly before the
original fuel, for arbitrary symbolic inputs to the exact scan program. -/
def ScanBound : Prop :=
  ∀ (d : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (fuel source target witness : OTerm α),
    D B Γ (scanGraph d fuel source target (suc witness)) →
    D B Γ (ltF witness fuel)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanBoundTargetsV1
