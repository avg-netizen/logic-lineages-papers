module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchControlChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomOpenProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelope (field nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawTickShapeEmitterProof (consOfGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal zeroAt compareNumbers)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeDispatchControlChecks (exact_DispatchControlAST)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalLiteralAtomicRawGuardProof (freeTest emitRawBottom)
open NumberedWindowInternalLiteralAtomicRawShapeProof (freeTerm bottomTerm freeReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem emitBottom (ty n : OTerm α) :
    D B Γ (unary emitRawBottom (bottomTerm ty) (freeTerm ty n)) := by
  let x := freeTerm ty n
  let xs : Fin 1 → OTerm α := ![x]
  have nilCode : D B Γ (unary (zeroAt 1) z x) := literalGraph 0 xs
  have typed := (freeReports (B := B) (Γ := Γ) ty n).2
  have fields := consOfGraph (field 0) (zeroAt 1) ty z xs typed nilCode
  exact consOfGraph (literal 1 3) (consOf (field 0) (zeroAt 1)) (numeral 3) (rawCons ty z)
    xs (literalGraph 3 xs) fields

theorem exact_FreeBottomLeafOpen : FreeBottomLeafOpen := by
  intro T leaf B α Γ ty n typed
  let q := freeTerm ty n
  let w : OTerm α := freeBottomPayload
  let r := bottomTerm ty
  let xs : Fin 3 → OTerm α := ![q,w,r]
  obtain ⟨isFree,typeField⟩ := freeReports (B := B) (Γ := Γ) ty n
  have control : D B Γ (bit (onRaw freeTest 0) xs) := onTape freeTest 0 (suc z) xs isFree
  have checkedType : D B Γ (bit (.composition T ![frameSlot 0 0]) xs) := by
    apply compositionValue T ![frameSlot 0 0] (suc z) xs ![ty] typed
    intro i
    obtain rfl := Fin.eq_zero i
    exact onTape (field 0) 0 ty xs typeField
  have checkedTarget : D B Γ (bit (.composition compareNumbers ![.projection 2,onRaw emitRawBottom 0]) xs) := by
    rw [exact_DispatchControlAST.2.2.2.1]
    apply compositionValue equalityTest ![.projection 2,onRaw emitRawBottom 0] (suc z) xs ![r,r]
      (equalitySelf r)
    intro i
    exact Fin.cases (projectionValue 2 xs)
      (Fin.cases (onTape emitRawBottom 0 r xs (emitBottom ty n)) (fun j => Fin.elim0 j)) i
  have payload : D B Γ (unary (nodeGood (literal 1 7) 0) (suc z) w) :=
    (packedNode (literal 1 7) (numeral 7) [] (literalGraph 7 ![w])).1
  have checkedWitness : D B Γ (bit (NumberedWindowInternalLiteralRootDispatchNumericProof.guard 7 0) xs) := by
    unfold NumberedWindowInternalLiteralRootDispatchNumericProof.guard
    apply compositionValue (nodeGood (literal 1 7) 0) ![.projection 1] (suc z) xs ![w] payload
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 xs
  have paid : D B Γ (bit (freeBottomLeaf T) xs) :=
    conjunctionAccept _ _ xs checkedWitness (conjunctionAccept _ _ xs checkedType checkedTarget)
  rw [freeBottomFront,if_pos rfl]
  exact successorBranchIntro (onRaw freeTest 0) (leaf 7) (freeBottomLeaf T) (suc z) z xs control paid

#print axioms exact_FreeBottomLeafOpen

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomOpenProofV2

