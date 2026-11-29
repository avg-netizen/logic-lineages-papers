module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapCompositionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapCompositionBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapCompositionProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalTagArithmeticSupportProof (addZero symm refl)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftValue matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1 (matrixPass)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassProofV1 (exact_InterchangeRowCompare)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeProofV1 (exact_MatrixInterchange)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapCompositionBoundProofV1 (exact_OpenMatrixShiftGapCompositionBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftRaw)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapCompositionTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem asPass (input cutoff raw out : OTerm α)
    (held : D B Γ (programGraph matrixShiftValue (suc out) ![input,cutoff,raw])) :
    D B Γ (matrixPass true matrixShiftBound input cutoff z raw out) :=
  inputsTransport matrixShiftValue (suc out) ![input,cutoff,raw]
    ![input,OrdinaryArithmetic.addTerm cutoff z,raw]
    (fun i => Fin.cases ⟨refl input⟩ (Fin.cases ⟨symm (addZero cutoff)⟩
      (Fin.cases ⟨refl raw⟩ (fun k => Fin.elim0 k))) i) held

theorem exact_OpenMatrixShiftGapComposition : OpenMatrixShiftGapComposition := by
  intro B α Γ raw amount step gap raised twice expected identity bounded first second combined
  have policy := exact_OpenMatrixShiftGapCompositionBound B α Γ amount step gap bounded
  exact exact_InterchangeRowCompare true matrixShiftBound matrixShiftBound matrixShiftBound matrixShiftBound
    raw amount step z (OrdinaryArithmetic.addTerm amount step) z gap z z z raised twice raw expected
    (exact_MatrixInterchange matrixShiftBound matrixShiftBound matrixShiftBound matrixShiftBound B α Γ raw)
    policy ⟨asPass amount z raw raised first,asPass step gap raised twice second,
      asPass z z raw raw identity,asPass (OrdinaryArithmetic.addTerm amount step) z raw expected combined⟩

#print axioms exact_OpenMatrixShiftGapComposition

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftGapCompositionProofV1
