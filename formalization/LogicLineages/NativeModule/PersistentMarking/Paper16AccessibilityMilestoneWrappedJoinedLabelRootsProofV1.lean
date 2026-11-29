module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelRootsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelRootsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z)
open ID1Completion.InternalTagArithmeticSupportProof (refl trans)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchNumericProof (shapes)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermRowProofV1 (exact_MatrixRawConsCongruence)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload lowerPayload)
open Paper16AccessibilityMilestoneWrappedJoinedLabelRootsTargetsV1

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem retapePayload (w raw payload : OTerm α)
    (witness : D B Γ (eqn w (rootWitnessTerm raw))) (same : D B Γ (eqn raw payload)) :
    D B Γ (eqn w (rootWitnessTerm payload)) := by
  obtain ⟨witness⟩ := witness
  obtain ⟨same⟩ := same
  exact ⟨trans witness (exact_MatrixRawConsCongruence (refl z)
    (exact_MatrixRawConsCongruence same (refl z)))⟩

theorem exact_LocalRootsFromMarkLower : LocalRootsFromMarkLower := by
  intro old wrapped leaf mark lower rest B α Γ ctx ty q w r payload tag arity fields le four count
    oldRun witness read shape guardRun leafRun
  by_cases isMark : tag = 0
  · subst tag
    have len : arity = 1 := by simpa [shapes] using four
    rw [len] at count
    cases fields with
    | nil => simp at count
    | cons label tail =>
      have tailNil : tail = [] := by simpa using count
      subst tail
      have known : D B Γ (eqn payload (markPayload label)) := by
        simpa only [markPayload,numeral] using shape
      exact mark B α Γ ctx ty q w r label (retapePayload w payload (markPayload label) witness known) oldRun
  · by_cases isLower : tag = 1
    · subst tag
      have len : arity = 0 := by simpa [shapes] using four
      rw [len] at count
      have noFields : fields = [] := by simpa using count
      subst fields
      have known : D B Γ (eqn payload (lowerPayload : OTerm α)) := by
        simpa only [lowerPayload,numeral,packedBody] using shape
      exact lower B α Γ ctx ty q w r (retapePayload w payload lowerPayload witness known) oldRun
    · have remaining : tag ∈ [2,3,4] := by
        simp
        omega
      exact rest B α Γ ctx ty q w r payload tag arity fields remaining four count oldRun witness read shape
        guardRun leafRun

#print axioms exact_LocalRootsFromMarkLower

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelRootsProofV1
