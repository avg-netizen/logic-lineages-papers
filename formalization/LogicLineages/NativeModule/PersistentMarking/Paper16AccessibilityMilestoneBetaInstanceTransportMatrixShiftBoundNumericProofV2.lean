module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundRowsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalArithmeticProgramsEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundNumericProofV2

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalArithmeticProgramsEvaluationProof (exactAdditionEvaluation)
open InternalApplicationValidityStackEvaluationProof (zeroEvaluation)
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalLessThanEvaluationProof (exactLessThanEvaluation)
open InternalEqualityTestEvaluationProof (vectorOne)
open NumberedWindowFieldAlgorithm (packNode)
open NumberedWindowAtomicRawStepFieldProof (nodePacked)
open NumberedWindowInternalSparsePathEnvelope (field run)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (atSlot)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundType boundIndex boundBeforeDepth)
open NumberedWindowInternalLiteralSingletonBoundRowsNumericProof (exact_LiteralBoundFields)
open NumberedWindowInternalLiteralLambdaLexicalGateNumericProof (evalConsOf evalBinaryComposition)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalLiteralSingletonAtomsNumericProof (retainSingleton)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2

theorem exact_MatrixBoundShiftValue : MatrixBoundShiftValue := by
  intro amount cutoff ty index
  let raw := packNode 1 [ty,index]
  let xs := amount ::ᵥ cutoff ::ᵥ raw ::ᵥ nil
  obtain ⟨t,i⟩ := exact_LiteralBoundFields raw ty index (nodePacked 1 [ty,index])
  have tyAt : evaluate boundType xs = ty := by
    rw [boundType,atSlot]
    exact t
  have indexAt : evaluate boundIndex xs = index := by
    rw [boundIndex,atSlot]
    exact i
  have comparison :
      evaluate boundBeforeDepth xs = if index < cutoff then 1 else 0 := by
    rw [boundBeforeDepth,evalBinaryComposition,indexAt]
    change _ = _
    exact exactLessThanEvaluation index cutoff
  have shiftIndex : evaluate shiftedMatrixIndex xs = index+amount := by
    rw [shiftedMatrixIndex,evalBinaryComposition,indexAt]
    exact exactAdditionEvaluation index amount
  have shifted : evaluate shiftedMatrixReport xs = packNode 1 [ty,index+amount]+1 := by
    rw [shiftedMatrixReport,evaluate,vectorOne]
    change evaluate shiftedMatrixNode xs + 1 = _
    rw [shiftedMatrixNode,evalConsOf,evalConsOf,evalConsOf,literalEvaluation,tyAt,shiftIndex,
      zeroEvaluation]
    rfl
  have stayed : evaluate retainSingleton xs = raw+1 := by
    rw [retainSingleton,evaluate,vectorOne]
    rfl
  change evaluate matrixShiftBound xs = _
  rw [matrixShiftBound,evalBranch,comparison]
  by_cases early : index < cutoff
  · simp only [if_pos early,Nat.one_ne_zero,if_false,stayed,raw]
  · simp only [if_neg early,if_true,shifted]

#print axioms exact_MatrixBoundShiftValue

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundNumericProofV2
