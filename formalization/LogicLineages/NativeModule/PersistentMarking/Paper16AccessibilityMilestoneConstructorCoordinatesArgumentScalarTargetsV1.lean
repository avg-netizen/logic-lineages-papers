module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentScalarTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)

/-- A member of either actually selected constructor bag passes the same
installed scalar program, in the same derivation context. -/
def ConstructorArgumentScalar : Prop :=
  ∀ (i : Program 1) (L : Program 3) (types : List Nat) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (x a : OTerm α),
    Nonempty (Derivation B Γ (programGraph (constructorArgument i L types) (suc z) ![x,a])) →
    Nonempty (Derivation B Γ (unary i (suc z) a))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentScalarTargetsV1
