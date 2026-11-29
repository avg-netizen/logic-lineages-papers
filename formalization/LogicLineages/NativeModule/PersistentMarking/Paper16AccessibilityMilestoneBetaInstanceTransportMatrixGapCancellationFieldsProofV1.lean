module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRawTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLeafProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationApplicationProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationFieldsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1 (cancellationTerm gapBounds)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationBoundProofV1 (exact_MatrixBoundGapCancellation)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLeafProofV1 (exact_MatrixGapCancellationAtoms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLambdaProofV1 (exact_MatrixGapCancellationLambda)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationHeadsProofV1
  (exact_MatrixGapCancellationOrdinary exact_MatrixGapCancellationNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationApplicationProofV1 (exact_MatrixGapCancellationApplication)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRawTargetsV1

attribute [local irreducible] programGraph

private theorem atBound (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty index arg amount cutoff position raised expected : OTerm α) :
    D B Γ (cancellationTerm H (namedTerm 1 ty index) arg amount cutoff position raised expected) := by
  let raw := namedTerm 1 ty index
  let A := gapBounds amount cutoff position ⊓
    (graph3 matrixShiftValue (suc raised) (suc amount) cutoff raw ⊓
      graph3 matrixShiftValue (suc expected) amount cutoff raw)
  have h : Derivation B (A :: Γ) A := Derivation.hypothesis List.mem_cons_self
  exact (exact_MatrixBoundGapCancellation H B α (A :: Γ) arg amount cutoff position ty index raised expected
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionLeft h)⟩
    ⟨Derivation.conjunctionRight (Derivation.conjunctionLeft h)⟩
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight h)⟩
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight h)⟩).map Derivation.implicationIntroduction

set_option maxHeartbeats 480000 in
theorem exact_MatrixGapCancellationFields : MatrixGapCancellationFields := by
  intro H B α Γ tag arity fields arg amount cutoff position raised expected raw listed len earlier
  dsimp only [raw] at earlier ⊢
  simp only [matrixHeaders,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with tag0|tag1|tag2|tag3|tag4|tag5|tag6
  · cases tag0
    rcases fields with _ | ⟨ty,_ | ⟨name,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact (exact_MatrixGapCancellationAtoms H B α Γ ty arg amount cutoff position raised expected).1 name
  · cases tag1
    rcases fields with _ | ⟨ty,_ | ⟨index,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact atBound H B α Γ ty index arg amount cutoff position raised expected
  · cases tag2
    rcases fields with _ | ⟨ty,_ | ⟨child,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact exact_MatrixGapCancellationLambda H B α Γ ty child arg amount cutoff position raised expected earlier
  · cases tag3
    rcases fields with _ | ⟨ty,_ | ⟨extra,rest⟩⟩ <;> simp at len
    exact (exact_MatrixGapCancellationAtoms H B α Γ ty arg amount cutoff position raised expected).2
  · cases tag4
    rcases fields with _ | ⟨head,_ | ⟨args,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact exact_MatrixGapCancellationOrdinary H B α Γ head args arg amount cutoff position raised expected earlier
  · cases tag5
    rcases fields with _ | ⟨head,_ | ⟨ty,_ | ⟨ident,_ | ⟨left,_ | ⟨right,_ | ⟨extra,rest⟩⟩⟩⟩⟩⟩ <;>
      simp at len
    exact exact_MatrixGapCancellationNumbered H B α Γ head ty ident left right arg amount cutoff position raised expected earlier
  · cases tag6
    rcases fields with _ | ⟨dom,_ | ⟨cod,_ | ⟨fn,_ | ⟨param,_ | ⟨extra,rest⟩⟩⟩⟩⟩ <;> simp at len
    exact exact_MatrixGapCancellationApplication H B α Γ dom cod fn param arg amount cutoff position raised expected earlier

#print axioms exact_MatrixGapCancellationFields

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationFieldsProofV1
