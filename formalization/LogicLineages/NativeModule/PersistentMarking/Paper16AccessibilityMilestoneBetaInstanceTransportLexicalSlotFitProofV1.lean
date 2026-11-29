module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLexicalSlotNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSlotFitProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptanceCalibrationProof (actualConjunctionEvaluation evalBranch)
open InternalEqualityTest (equalityTest)
open InternalEqualityTestEvaluationProof (exactEqualityEvaluation)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt flagOfCell headTailOfCell)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (compositeTwo)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalCoverLexicalSlotTargets
open NumberedWindowInternalCoverLexicalSlotNumericProof (exact_CoverPhysicalContextDrop)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1

private theorem headOfDrop (ctx : List Nat) (index : Nat) :
    (ctx.drop index).head? = ctx[index]? := by
  induction index generalizing ctx with
  | zero => cases ctx <;> rfl
  | succ index ih =>
    cases ctx with
    | nil => simp
    | cons ty rest => exact ih rest

private theorem emptyCell : run cellGood 0 = 0 := by
  unfold run cellGood
  rw [evalBranch] <;> rfl

theorem exact_PhysicalLexicalSlotFit : LexicalSlotFit := by
  intro ctx index ty
  let xs := index ::ᵥ pack ctx ::ᵥ ty ::ᵥ nil
  have cell : evaluate dropped xs = pack (ctx.drop index) := by
    change evaluate dropContext (index ::ᵥ pack ctx ::ᵥ nil) = pack (ctx.drop index)
    exact exact_CoverPhysicalContextDrop index ctx
  have live : evaluate inhabited xs = run cellGood (pack (ctx.drop index)) := by
    change run cellGood (evaluate dropped xs) = _
    rw [cell]
  have check : evaluate (binary equalityTest atType (.projection 2)) xs =
      if run cellHead (pack (ctx.drop index)) = ty then 1 else 0 := by
    unfold binary
    rw [compositeTwo]
    change evaluate equalityTest (run cellHead (evaluate dropped xs) ::ᵥ ty ::ᵥ nil) = _
    rw [cell,exactEqualityEvaluation]
  change evaluate slotCheck xs = _
  rw [slotCheck,actualConjunctionEvaluation,live,check,← headOfDrop ctx index]
  cases ctx.drop index with
  | nil => simp [pack,emptyCell]
  | cons h t =>
    have valid : run cellGood (pack (h :: t)) = 1 := flagOfCell (cellAt h (pack t))
    have read : run cellHead (pack (h :: t)) = h := (headTailOfCell (cellAt h (pack t))).1
    rw [valid,read]
    by_cases ht : h = ty <;> simp [ht]

#print axioms exact_PhysicalLexicalSlotFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSlotFitProofV1
