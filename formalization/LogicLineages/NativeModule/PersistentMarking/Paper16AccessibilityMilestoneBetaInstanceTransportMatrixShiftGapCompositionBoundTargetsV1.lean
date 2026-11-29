module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapCompositionBoundTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1 (interchangeBound)

/-- The actual four-shift bound policy: insert amount at zero, then step at a
position inside that inserted gap; compare zero shift followed by amount+step.
Every recursive binder increases all four physical cutoffs together. -/
def OpenMatrixShiftGapCompositionBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (amount step gap : OTerm α),
    D B Γ (ltF gap (suc amount)) →
    D B Γ (interchangeBound matrixShiftBound matrixShiftBound matrixShiftBound matrixShiftBound
      amount step z (OrdinaryArithmetic.addTerm amount step) z gap z z)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapCompositionBoundTargetsV1
