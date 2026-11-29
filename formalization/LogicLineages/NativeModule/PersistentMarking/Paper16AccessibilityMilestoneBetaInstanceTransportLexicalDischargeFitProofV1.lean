module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPairingEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeFitProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch)
open ID1Completion.InternalEqualityTestEvaluationProof (exactEqualityEvaluation exactPredecessorEvaluation)
open ID1Completion.InternalRawListRecursionEvaluationProof (actualRawListRecursionEvaluation foldedValue)
open ID1Completion.InternalUnpairEvaluationProof (exactUnpairEvaluation)
open ID1Completion.InternalPairingEvaluationProof (exactPairingEvaluation)
open ID1Completion.InternalListCodecEvaluationProof (consEvaluation)
open NumberedMultisetNumeric (numbersNumber)
open NumberedMultisetNumericSupportProof (numbersRoundTrip)
open NumberedWindowLexicalAlgorithm (Requirement empty slot restrict join discharge)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (vectorTwo vectorOne)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1

private theorem evalIndex (index ty prev binder : Nat) :
    evaluate dischargeIndex (Nat.pair index ty ::ᵥ prev ::ᵥ binder ::ᵥ nil) = index := by
  change evaluate ID1Completion.InternalUnpair.left
    (List.Vector.ofFn fun _ : Fin 1 => Nat.pair index ty) = index
  rw [vectorOne,(exactUnpairEvaluation _).1,Nat.unpair_pair]

private theorem evalType (index ty prev binder : Nat) :
    evaluate dischargeType (Nat.pair index ty ::ᵥ prev ::ᵥ binder ::ᵥ nil) = ty := by
  change evaluate ID1Completion.InternalUnpair.right
    (List.Vector.ofFn fun _ : Fin 1 => Nat.pair index ty) = ty
  rw [vectorOne,(exactUnpairEvaluation _).2,Nat.unpair_pair]

private theorem evalZero (index ty binder : Nat) :
    evaluate dischargeStep (Nat.pair index ty ::ᵥ 0 ::ᵥ binder ::ᵥ nil) = 0 := by
  rw [dischargeStep,evalBranch] <;> rfl

private theorem evalNewest (ty tail binder : Nat) :
    evaluate dischargeStep (Nat.pair 0 ty ::ᵥ (tail+1) ::ᵥ binder ::ᵥ nil) =
      if ty = binder then tail+1 else 0 := by
  let xs := Nat.pair 0 ty ::ᵥ (tail+1) ::ᵥ binder ::ᵥ nil
  have same : evaluate dischargeSame xs = if ty = binder then 1 else 0 := by
    unfold dischargeSame
    rw [evaluate,vectorTwo]
    change evaluate ID1Completion.InternalEqualityTest.equalityTest (evaluate dischargeType xs ::ᵥ binder ::ᵥ nil) = _
    rw [evalType]
    exact exactEqualityEvaluation ty binder
  change evaluate dischargeStep xs = _
  rw [dischargeStep,evalBranch]
  change (if tail+1 = 0 then 0 else
    evaluate (ID1Completion.InternalAcceptance.branch dischargeIndex dischargeDrop dischargeKeep) xs) = _
  rw [if_neg (Nat.succ_ne_zero tail),evalBranch,evalIndex,if_pos rfl]
  rw [dischargeDrop,evalBranch,same]
  by_cases h : ty = binder <;> simp [h] <;> rfl

private theorem evalOlder (index ty tail binder : Nat) :
    evaluate dischargeStep (Nat.pair (index+1) ty ::ᵥ (tail+1) ::ᵥ binder ::ᵥ nil) =
      (1 + Nat.pair (Nat.pair index ty) tail) + 1 := by
  let xs := Nat.pair (index+1) ty ::ᵥ (tail+1) ::ᵥ binder ::ᵥ nil
  have pred : evaluate dischargePred xs = index := by
    change evaluate ID1Completion.InternalEqualityTest.predecessor
      (List.Vector.ofFn fun _ : Fin 1 => evaluate dischargeIndex xs) = _
    rw [vectorOne,evalIndex,exactPredecessorEvaluation] <;> rfl
  have tailCode : evaluate dischargeTail xs = tail := by
    change evaluate ID1Completion.InternalEqualityTest.predecessor
      (List.Vector.ofFn fun _ : Fin 1 => tail+1) = _
    rw [vectorOne,exactPredecessorEvaluation] <;> rfl
  have cell : evaluate dischargeEntry xs = Nat.pair index ty := by
    rw [dischargeEntry,evaluate,vectorTwo]
    change evaluate ID1Completion.InternalPairing.pairing (evaluate dischargePred xs ::ᵥ evaluate dischargeType xs ::ᵥ nil) = _
    rw [pred,evalType]
    exact exactPairingEvaluation index ty
  change evaluate dischargeStep xs = _
  rw [dischargeStep,evalBranch]
  change (if tail+1 = 0 then 0 else
    evaluate (ID1Completion.InternalAcceptance.branch dischargeIndex dischargeDrop dischargeKeep) xs) = _
  rw [if_neg (Nat.succ_ne_zero tail),evalBranch,evalIndex,if_neg (Nat.succ_ne_zero index)]
  change Nat.succ (evaluate ID1Completion.InternalListCodec.consCode
    (List.Vector.ofFn fun i : Fin 2 =>
      evaluate ((![dischargeEntry,dischargeTail] : Fin 2 → Program 3) i) xs)) = _
  rw [NumberedWindowInternalFreshProbeDispatchProgramControlProof.vectorTwo]
  change Nat.succ (evaluate ID1Completion.InternalListCodec.consCode
    (evaluate dischargeEntry xs ::ᵥ evaluate dischargeTail xs ::ᵥ nil)) = _
  rw [cell,tailCode,consEvaluation] <;> rfl

private theorem stepFit (binder index ty : Nat) (old : Requirement) :
    evaluate dischargeStep
      (Nat.pair index ty ::ᵥ positiveRequirementCode old ::ᵥ binder ::ᵥ nil) =
    positiveRequirementCode
      (match index with
      | 0 => restrict (ty == binder) old
      | i+1 => join (slot i ty) old) := by
  rcases old with ⟨valid,req⟩
  cases valid
  · cases index <;> simp only [positiveRequirementCode, restrict, join, slot,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte] <;> exact evalZero _ _ _
  · cases index with
    | zero =>
      rw [show positiveRequirementCode (true,req) = requirementCode req + 1 from rfl,evalNewest]
      by_cases h : ty = binder <;> simp [positiveRequirementCode,restrict,h]
    | succ index =>
      rw [show positiveRequirementCode (true,req) = requirementCode req + 1 from rfl,evalOlder]
      rfl

private theorem evalFold (binder : Nat) (req : List (Nat × Nat)) :
    (req.map fun p => Nat.pair p.1 p.2).foldr
      (fun entry rest => evaluate dischargeStep (entry ::ᵥ rest ::ᵥ binder ::ᵥ nil)) 1 =
      positiveRequirementCode (discharge binder req) := by
  induction req with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨i,ty⟩
    simp only [List.map_cons,List.foldr_cons,ih]
    cases i <;> exact stepFit binder _ ty (discharge binder tail)

theorem exact_PhysicalLexicalDischargeFit : LexicalDischargeFit := by
  intro binder req
  unfold requirementDischarge
  rw [actualRawListRecursionEvaluation]
  change foldedValue (constantOne 1) dischargeStep (binder ::ᵥ nil) (requirementCode req) = _
  rw [foldedValue,requirementCode,numbersRoundTrip]
  exact evalFold binder req

#print axioms exact_PhysicalLexicalDischargeFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeFitProofV1
