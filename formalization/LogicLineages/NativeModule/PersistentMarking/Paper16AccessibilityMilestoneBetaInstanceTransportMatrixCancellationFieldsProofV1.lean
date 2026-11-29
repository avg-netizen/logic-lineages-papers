module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRawTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationLeafProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationLambdaProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationApplicationProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationFieldsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationTargetsV2 (cancellationTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationBoundProofV1 (exact_MatrixBoundCancellation)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationLeafProofV1 (exact_MatrixCancellationAtoms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationLambdaProofV2 (exact_MatrixCancellationLambda)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1
  (exact_MatrixCancellationOrdinary exact_MatrixCancellationNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationApplicationProofV1 (exact_MatrixCancellationApplication)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationRawTargetsV1

attribute [local irreducible] programGraph

private theorem atBound (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty index arg amount cutoff raised expected : OTerm α) :
    D B Γ (cancellationTerm H (namedTerm 1 ty index) arg amount cutoff raised expected) := by
  let raw := namedTerm 1 ty index
  let A := graph3 matrixShiftValue (suc raised) (suc amount) cutoff raw ⊓
    graph3 matrixShiftValue (suc expected) amount cutoff raw
  have h : Derivation B (A :: Γ) A := Derivation.hypothesis List.mem_cons_self
  exact (exact_MatrixBoundCancellation H B α (A :: Γ) arg amount cutoff ty index raised expected
    ⟨Derivation.conjunctionLeft h⟩ ⟨Derivation.conjunctionRight h⟩).map Derivation.implicationIntroduction

set_option maxHeartbeats 480000 in
theorem exact_MatrixCancellationFields : MatrixCancellationFields := by
  intro H B α Γ tag arity fields arg amount cutoff raised expected raw listed len earlier
  dsimp only [raw] at earlier ⊢
  simp only [matrixHeaders,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with tag0|tag1|tag2|tag3|tag4|tag5|tag6
  · cases tag0
    rcases fields with _ | ⟨ty,_ | ⟨name,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact (exact_MatrixCancellationAtoms H B α Γ ty arg amount cutoff raised expected).1 name
  · cases tag1
    rcases fields with _ | ⟨ty,_ | ⟨index,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact atBound H B α Γ ty index arg amount cutoff raised expected
  · cases tag2
    rcases fields with _ | ⟨ty,_ | ⟨child,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact exact_MatrixCancellationLambda H B α Γ ty child arg amount cutoff raised expected earlier
  · cases tag3
    rcases fields with _ | ⟨ty,_ | ⟨extra,rest⟩⟩ <;> simp at len
    exact (exact_MatrixCancellationAtoms H B α Γ ty arg amount cutoff raised expected).2
  · cases tag4
    rcases fields with _ | ⟨head,_ | ⟨args,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    exact exact_MatrixCancellationOrdinary H B α Γ head args arg amount cutoff raised expected earlier
  · cases tag5
    rcases fields with _ | ⟨head,_ | ⟨ty,_ | ⟨ident,_ | ⟨left,_ | ⟨right,_ | ⟨extra,rest⟩⟩⟩⟩⟩⟩ <;>
      simp at len
    exact exact_MatrixCancellationNumbered H B α Γ head ty ident left right arg amount cutoff raised expected earlier
  · cases tag6
    rcases fields with _ | ⟨dom,_ | ⟨cod,_ | ⟨fn,_ | ⟨param,_ | ⟨extra,rest⟩⟩⟩⟩⟩ <;> simp at len
    exact exact_MatrixCancellationApplication H B α Γ dom cod fn param arg amount cutoff raised expected earlier

#print axioms exact_MatrixCancellationFields

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationFieldsProofV1
