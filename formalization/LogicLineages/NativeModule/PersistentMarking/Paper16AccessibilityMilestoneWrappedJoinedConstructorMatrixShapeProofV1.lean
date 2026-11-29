module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedConstructorMatrixShapeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedConstructorMatrixShapeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
  (exact_MatrixColumnReports matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
  (exact_MatrixProjectedOrdinary exact_MatrixProjectedNumbered)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotClassSyntaxProofV1 (slotParentRename)
open Paper16AccessibilityMilestoneWrappedJoinedConstructorMatrixShapeTargetsV1

attribute [local irreducible] programGraph

private theorem sameTermImage {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (M : Program 3) (input depth raw observed expected : OTerm α)
    (actual : D B Γ (matrixColumnReport true M input depth raw observed))
    (projected : D B Γ (matrixColumnReport true M input depth raw expected)) :
    D B Γ (eqn observed expected) :=
  (valueUnique (singletonMatrixValue M) (suc observed) (suc expected) ![input,depth,raw]
    actual projected).map cancelSuc

private theorem projectNumberedSlot {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (M : Program 3) (extras : Bool)
    (input depth h written stamp fixed moving fixedImage movingImage : OTerm α)
    (move : D B Γ (matrixColumnReport false M input depth moving movingImage))
    (stay : D B Γ (matrixColumnReport false M input depth fixed fixedImage)) :
    D B Γ (matrixColumnReport true M input depth
      (slotParent true extras h written stamp fixed moving)
      (slotParent true extras h written stamp fixedImage movingImage)) := by
  cases extras with
  | false =>
    exact exact_MatrixProjectedNumbered M B α Γ input depth h written stamp
      moving fixed movingImage fixedImage move stay
  | true =>
    exact exact_MatrixProjectedNumbered M B α Γ input depth h written stamp
      fixed moving fixedImage movingImage stay move

theorem exact_OpenConstructorSlotMatrixImages : OpenConstructorSlotMatrixImages := by
  intro M B α Γ numbered extras input depth h written stamp fixedField left right ml mr
    observedLeft observedRight goal leftParent rightParent leftArgs rightArgs use
  cases numbered with
  | false =>
    have leftProjected : D B Γ (matrixColumnReport true M input depth
        (slotParent false extras h written stamp fixedField left)
        (slotParent false extras h written stamp fixedField ml)) :=
      exact_MatrixProjectedOrdinary M B α Γ input depth h left ml leftArgs
    have rightProjected : D B Γ (matrixColumnReport true M input depth
        (slotParent false extras h written stamp fixedField right)
        (slotParent false extras h written stamp fixedField mr)) :=
      exact_MatrixProjectedOrdinary M B α Γ input depth h right mr rightArgs
    have leftEqual := sameTermImage M input depth
      (slotParent false extras h written stamp fixedField left) observedLeft _ leftParent leftProjected
    have rightEqual := sameTermImage M input depth
      (slotParent false extras h written stamp fixedField right) observedRight _ rightParent rightProjected
    have finish := use α id Γ fixedField
      (fun p member => by simpa only [renameIdentity] using member) trivial
      (by simpa only [Term.relabel_id] using leftEqual)
      (by simpa only [Term.relabel_id] using rightEqual)
    simpa only [renameIdentity] using finish
  | true =>
    apply exact_MatrixColumnReports false M B α Γ input depth fixedField goal
    intro β j Δ mf keep fixedArgs
    have leftSeen := renameInto leftParent j Δ keep
    rw [matrixColumnReportRename,slotParentRename] at leftSeen
    have rightSeen := renameInto rightParent j Δ keep
    rw [matrixColumnReportRename,slotParentRename] at rightSeen
    have leftMoved := renameInto leftArgs j Δ keep
    rw [matrixColumnReportRename] at leftMoved
    have rightMoved := renameInto rightArgs j Δ keep
    rw [matrixColumnReportRename] at rightMoved
    have leftProjected := projectNumberedSlot M extras (input.relabel j) (depth.relabel j)
      (h.relabel j) (written.relabel j) (stamp.relabel j) (fixedField.relabel j) (left.relabel j)
      mf (ml.relabel j) leftMoved fixedArgs
    have rightProjected := projectNumberedSlot M extras (input.relabel j) (depth.relabel j)
      (h.relabel j) (written.relabel j) (stamp.relabel j) (fixedField.relabel j) (right.relabel j)
      mf (mr.relabel j) rightMoved fixedArgs
    have leftEqual := sameTermImage M (input.relabel j) (depth.relabel j) _ _ _ leftSeen leftProjected
    have rightEqual := sameTermImage M (input.relabel j) (depth.relabel j) _ _ _ rightSeen rightProjected
    exact use β j Δ mf keep fixedArgs leftEqual rightEqual

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedConstructorMatrixShapeProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedConstructorMatrixShapeProofV1.exact_OpenConstructorSlotMatrixImages
