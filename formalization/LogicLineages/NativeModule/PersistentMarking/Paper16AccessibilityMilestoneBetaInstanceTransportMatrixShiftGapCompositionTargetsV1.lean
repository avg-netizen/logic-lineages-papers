module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapCompositionBoundTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapCompositionTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftRaw)

/-- Actual physical composition on any source with its original zero-shift
identity report. The second cutoff lies inside the gap inserted by the first
shift. No bound policy, shift naturality or numerical reflection is assumed. -/
def OpenMatrixShiftGapComposition : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw amount step gap raised twice expected : OTerm α),
    D B Γ (zeroShiftRaw raw) → D B Γ (ltF gap (suc amount)) →
    D B Γ (programGraph matrixShiftValue (suc raised) ![amount,z,raw]) →
    D B Γ (programGraph matrixShiftValue (suc twice) ![step,gap,raised]) →
    D B Γ (programGraph matrixShiftValue (suc expected) ![OrdinaryArithmetic.addTerm amount step,z,raw]) →
    D B Γ (eqn twice expected)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapCompositionTargetsV1
