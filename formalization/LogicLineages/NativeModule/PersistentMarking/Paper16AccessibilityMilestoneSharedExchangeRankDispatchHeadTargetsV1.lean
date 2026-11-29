module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1

/-! Exact original rank dispatch depends on the actual recorded head
coordinate, including across distinct original contexts. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRankDispatchHeadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headCode rankDispatch)

def RankDispatchSameHead : Prop :=
  ∀ (rows : List (Nat × Nat)) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x y head rank : OTerm α),
    D B Γ (unary headCode head x) →
    D B Γ (unary headCode head y) →
    D B Γ (unary (rankDispatch rows) rank x) →
    D B Γ (unary (rankDispatch rows) rank y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRankDispatchHeadTargetsV1
