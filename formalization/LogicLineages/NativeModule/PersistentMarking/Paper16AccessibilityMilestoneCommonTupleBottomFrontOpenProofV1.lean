module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof

/-! Exact open arithmetic introduction of the original zero-field bottom
rule, from genuine source/target syntax and actual annotation reports.
Frozen target9c690e39684bff77f48e9b828062603ceb49faf96679961d84008727e9738a60. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBottomFrontOpenProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof (equalityReject)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal zeroAt compareNumbers)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalLiteralAtomicRawShapeProof (bottomTerm)
open Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

set_option maxHeartbeats 600000 in
theorem exact_BottomFrontOpen : BottomFrontOpen := by
  intro V Ann old B α Γ q ty source target annotation different
  let r := bottomTerm ty
  let w : OTerm α := bottomPayload
  let xs : Fin 3 → OTerm α := ![q,w,r]
  have src : D B Γ (bit (onRaw V 0) xs) := onTape V 0 (suc z) xs source
  have dst : D B Γ (bit (onRaw V 2) xs) := onTape V 2 (suc z) xs target
  have nilCode : D B Γ (programGraph (zeroAt 3) z xs) := literalGraph 0 xs
  have typeCode : D B Γ (programGraph (onRaw Ann 0) ty xs) := onTape Ann 0 ty xs annotation
  have fields := consOfGraph (onRaw Ann 0) (zeroAt 3) ty z xs typeCode nilCode
  have out : D B Γ (programGraph (bottomOutput Ann) r xs) :=
    consOfGraph (literal 3 3) (consOf (onRaw Ann 0) (zeroAt 3)) (numeral 3) (rawCons ty z)
      xs (literalGraph 3 xs) fields
  have sameTarget : D B Γ (bit (.composition compareNumbers ![.projection 2,bottomOutput Ann]) xs) := by
    rw [exact_DispatchControlAST.2.2.2.1]
    apply compositionValue equalityTest ![.projection 2,bottomOutput Ann] (suc z) xs ![r,r] (equalitySelf r)
    intro i
    exact Fin.cases (projectionValue 2 xs) (Fin.cases out (fun i => Fin.elim0 i)) i
  have comparison : D B Γ (programGraph (.composition compareNumbers ![.projection 0,.projection 2]) z xs) := by
    rw [exact_DispatchControlAST.2.2.2.1]
    apply compositionValue equalityTest ![.projection 0,.projection 2] z xs ![q,r] (equalityReject q r different)
    intro i
    exact Fin.cases (projectionValue 0 xs) (Fin.cases (projectionValue 2 xs) (fun i => Fin.elim0 i)) i
  have apart : D B Γ (bit bottomDifferent xs) :=
    zeroBranchIntro (.composition compareNumbers ![.projection 0,.projection 2]) (literal 3 1)
      (constantZero 3) (suc z) xs comparison (literalGraph 1 xs)
  have payload : D B Γ (unary (nodeGood (literal 1 7) 0) (suc z) w) :=
    (packedNode (literal 1 7) (numeral 7) [] (literalGraph 7 ![w])).1
  have witness : D B Γ (bit (guard 7 0) xs) := by
    unfold NumberedWindowInternalLiteralRootDispatchNumericProof.guard
    apply compositionValue (nodeGood (literal 1 7) 0) ![.projection 1] (suc z) xs ![w] payload
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  change D B Γ (bit (bottomLeaf V Ann) xs)
  exact conjunctionAccept _ _ xs witness (conjunctionAccept _ _ xs src
    (conjunctionAccept _ _ xs dst (conjunctionAccept _ _ xs apart sameTarget)))

#print axioms exact_BottomFrontOpen
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBottomFrontOpenProofV1
