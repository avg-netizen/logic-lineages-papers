module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAtomsNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeArgsNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeStepDataProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoStepDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTableEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

/-! All-input calibration of the literal two-column original exchange table.
Frozen target SHA-256 `74f8086a7910984214796f95342b45a500c72cf0f0a7f911f56b7ef42d0cb58c`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeCalibrationProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (constantZero)
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalLessThan (constantOne)
open NumberedWindowExchangeAlgorithm (bits next table row)
open NumberedWindowPairAlgorithm (decode pair)
open NumberedWindowExchangeAtoms (HeadPairs)
open NumberedWindowInternalAuxExchangeMemoStepDataProof (args foundKey missingKey)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (vectorOne vectorThree compositeTwo)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchRow scratchTable)
open NumberedWindowInternalSparseFieldParserTableEvaluationProof (rowZero rowSucc lookupAt)
open NumberedWindowInternalSparsePairEvaluationProof (pairValue consValue)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open NumberedWindowSyntaxAlgorithm (syntaxBits)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackExchangeAtomsNumericProofV1 (exact_LiteralExchangeBagFit)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermNumericProofV1 (exact_ExchangeTermStepFit)
open Paper16AccessibilityMilestoneStructuralStackExchangeArgsNumericProofV1 (exact_ExchangeArgsStepFit)
open Paper16AccessibilityMilestoneStructuralStackExchangeStepDataProofV1 (exchangeAndValue exchangeCodePair)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2

theorem exact_ExchangeStepFit : ExchangeStepFit := by
  intro hp H D B heads decl bags i old previous
  cases active : decode (i+1) with
  | none =>
    rw [exchangeCode,active,exchangeStage,evalBranch,missingKey i old active]
    rfl
  | some view =>
    obtain ⟨a,b⟩ := view
    have found := (foundKey i old a b active).1
    have term := exact_ExchangeTermStepFit hp H D B heads decl bags i old a b active previous
    have argsResult := exact_ExchangeArgsStepFit hp i old a b active previous
    rw [exchangeStage,evalBranch,found,if_neg (Nat.one_ne_zero),consOf,compositeTwo,consValue,term,argsResult]
    simp only [exchangeCode,next,active,Option.map_some,Option.getD_some]

private theorem exchangeTable (hp : HeadPairs) (H : Program 2) (D : Program 1) (B : Program 2)
    (heads : ExchangeHeadFit hp H) (decl : DeclarationTypeFit D) (bags : ExchangeBagFit B) (k : Nat) :
    evaluate (scratchRow (constantOne 2) (exchangeStage H D B)) (k ::ᵥ 0 ::ᵥ 0 ::ᵥ nil) =
      exchangeCode hp k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      rw [rowZero]
      change 1 = exchangeCode hp (pair 0 0)
      rw [exchangeCodePair]
      rfl
    | succ i =>
      rw [rowSucc]
      apply exact_ExchangeStepFit hp H D B heads decl bags
      intro child less
      rw [lookupAt (constantOne 2) (exchangeStage H D B) (0 ::ᵥ 0 ::ᵥ nil) i child (Nat.le_of_lt_succ less)]
      exact ih child less

private theorem selectedRowValue (hp : HeadPairs) (H : Program 2) (D : Program 1) (B : Program 2)
    (heads : ExchangeHeadFit hp H) (decl : DeclarationTypeFit D) (bags : ExchangeBagFit B)
    (a b : Nat) :
    evaluate (exchangeRow H D B) (a ::ᵥ b ::ᵥ nil) =
      pair (row hp a b).1.toNat (row hp a b).2.toNat + 1 := by
  unfold exchangeRow
  rw [evaluate,vectorThree]
  change evaluate (scratchRow (constantOne 2) (exchangeStage H D B))
    (evaluate NumberedWindowInternalSparsePair.pair (a ::ᵥ b ::ᵥ nil) ::ᵥ 0 ::ᵥ 0 ::ᵥ nil) = _
  rw [pairValue,exchangeTable hp H D B heads decl bags,exchangeCodePair]

theorem exact_ExchangeColumnsFit : ExchangeColumnsFit := by
  intro H D s terms V heads decl valid a b
  let xs := a ::ᵥ b ::ᵥ nil
  let hp := s.equivalentHeads
  let r := row hp a b
  let select (p : Program 2) (v : Nat) (pFit : evaluate p xs = v) :
      evaluate (.composition V (fun _ : Fin 1 => p)) xs = (if terms then (syntaxBits v).1 else (syntaxBits v).2).toNat := by
    rw [evaluate,vectorOne,pFit]
    exact valid v
  have left := select (.projection 0) a (by rfl)
  have right := select (.projection 1) b (by rfl)
  have both := headTailOfCell (cellAt r.1.toNat r.2.toNat)
  have value : evaluate (.composition (if terms then cellHead else cellTail)
      (fun _ : Fin 1 => exchangeRow H D rawExchangeBag)) xs = (if terms then r.1 else r.2).toNat := by
    rw [evaluate,vectorOne,selectedRowValue hp H D rawExchangeBag heads decl exact_LiteralExchangeBagFit a b]
    cases terms
    · exact both.2
    · exact both.1
  have all := exchangeAndValue _ _ xs _ _ left (exchangeAndValue _ _ xs _ _ right value)
  cases terms <;>
    simpa only [exchangeColumn, bits, xs, hp, r, Bool.false_eq_true, if_false, if_true,
      Bool.and_assoc] using all

#print axioms exact_ExchangeStepFit
#print axioms exact_ExchangeColumnsFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeCalibrationProofV1
