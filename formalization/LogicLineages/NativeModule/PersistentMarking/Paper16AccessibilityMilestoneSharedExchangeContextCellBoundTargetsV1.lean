module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1

/-! One genuine sparse field cell fits one step of the original
lambda-witness bound, with both field coordinates already bounded. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextCellBoundTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)

def OpenSparseCellLambdaBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (head tail bound : OTerm α),
    D B Γ (ltF head (suc bound)) → D B Γ (ltF tail (suc bound)) →
    D B Γ (ltF (rawCons head tail) (lambdaWitnessTerm bound))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextCellBoundTargetsV1
