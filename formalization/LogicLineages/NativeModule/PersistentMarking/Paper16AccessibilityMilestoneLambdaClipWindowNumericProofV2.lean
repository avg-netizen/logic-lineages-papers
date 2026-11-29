module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

/-! Numeric proof of the frozen `LambdaClipWindowCalibrated`
(`Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2`; Fable D, 27 November 2026).

The one numeric fact: if the head cell of `raw` is 2 then `intrinsicWindow s ctx raw ≠ 1`.
Either `raw` is not a node (then the syntax bit, hence the packed window, is false and the
value is 0), or it is a node with tag 2, whose annotation is an arrow code `pair _ _ + 1`, so
the value is 0 or at least 2. The pattern of the module is that of
`Paper16AccessibilityMilestoneVariableFrontWindowNumericProofV2`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaClipWindowNumericProofV2

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch constantZero)
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalEqualityTest (equalityTest)
open InternalEqualityTestEvaluationProof (exactEqualityEvaluation)
open NumberedWindowScalarAlgorithm (Settings admitted)
open NumberedWindowSyntaxAlgorithm (syntaxBits)
open NumberedWindowFieldAlgorithm (unpackNode unpack)
open NumberedWindowInternalSparseTypedRawTargets (packedWindow)
open NumberedWindowInternalAuxWindowMemoTargets
  (intrinsicWindow intrinsicType IntrinsicWindowCalibrated)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (compositeTwo literalEvaluation)
open NumberedWindowInternalSparseFieldCell (chosenCell cellHead)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (headTailOfCell nodeOfCell noNode)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2

private theorem onRawValue (P : Program 1) (ctx raw : Nat) :
    evaluate (onRaw P) (ctx ::ᵥ raw ::ᵥ nil) = run P raw := rfl

private theorem equalityAt {m : Nat} (p q : Program m) (v : List.Vector Nat m) :
    evaluate (.composition equalityTest ![p, q]) v =
      if evaluate p v = evaluate q v then 1 else 0 :=
  (compositeTwo equalityTest p q v).trans (exactEqualityEvaluation _ _)

/-- A code that is not a node is rejected by the packed window at every type. -/
private theorem missingNodeWindow (s : Settings) (ctx ty raw : Nat)
    (missing : unpackNode raw = none) : packedWindow s ctx ty raw = false := by
  have syn : (syntaxBits raw).1 = false := by
    change (unpackNode raw).any _ = false
    rw [missing]
    rfl
  have rejected (g : List Nat) : admitted s g ty raw = false := by
    unfold admitted NumberedWindowLexicalAlgorithm.typed
    rw [syn]
    rfl
  unfold packedWindow
  cases unpack ctx with
  | none => rfl
  | some g => exact rejected g

/-- A code that is not a node has intrinsic window value zero. -/
private theorem missingNodeValue (s : Settings) (ctx raw : Nat)
    (missing : unpackNode raw = none) : intrinsicWindow s ctx raw = 0 := by
  change (if packedWindow s ctx (intrinsicType raw) raw = true then intrinsicType raw + 1 else 0) = 0
  rw [missingNodeWindow s ctx (intrinsicType raw) raw missing]
  rfl

/-- The intrinsic window never reports the ground code at a key whose head cell is 2. -/
private theorem lambdaTagWindow (s : Settings) (ctx raw : Nat) (tag : run cellHead raw = 2) :
    intrinsicWindow s ctx raw ≠ 1 := by
  cases found : chosenCell raw with
  | none =>
    rw [missingNodeValue s ctx raw (noNode found)]
    exact Nat.zero_ne_one
  | some cell =>
    obtain ⟨h, t⟩ := cell
    have head : h = 2 := (headTailOfCell found).1.symm.trans tag
    subst head
    have node := nodeOfCell found
    cases body : unpack t with
    | none =>
      rw [body] at node
      rw [missingNodeValue s ctx raw node]
      exact Nat.zero_ne_one
    | some fs =>
      rw [body] at node
      have read : unpackNode raw = some (2, fs) := node
      have arrowCode : intrinsicType raw ≠ 0 := by
        change ((unpackNode raw).map (fun p => NumberedWindowAnnotationAlgorithm.termParts
          (NumberedWindowAnnotationAlgorithm.table raw) p.1 p.2)).getD 0 ≠ 0
        rw [read]
        exact Nat.succ_ne_zero _
      change (if packedWindow s ctx (intrinsicType raw) raw = true then intrinsicType raw + 1
        else 0) ≠ 1
      split
      · intro same
        exact arrowCode (Nat.succ.inj same)
      · exact Nat.zero_ne_one

theorem exact_LambdaClipWindowCalibrated : LambdaClipWindowCalibrated := by
  intro s base calibrated ctx raw
  change evaluate (branch (onRaw lambdaTag) base (clipOne base)) (ctx ::ᵥ raw ::ᵥ nil) =
    intrinsicWindow s ctx raw
  rw [evalBranch]
  by_cases off : evaluate (onRaw lambdaTag) (ctx ::ᵥ raw ::ᵥ nil) = 0
  · rw [if_pos off]
    exact calibrated ctx raw
  · rw [if_neg off]
    have tag : run cellHead raw = 2 := by
      rw [onRawValue] at off
      have value : run lambdaTag raw =
          if run cellHead raw = run (literal 1 2) raw then 1 else 0 :=
        equalityAt cellHead (literal 1 2) (raw ::ᵥ nil)
      have literalTwo : run (literal 1 2) raw = 2 := literalEvaluation 1 2 (raw ::ᵥ nil)
      rw [value, literalTwo] at off
      by_cases same : run cellHead raw = 2
      · exact same
      · rw [if_neg same] at off
        exact False.elim (off rfl)
    have notOne : evaluate base (ctx ::ᵥ raw ::ᵥ nil) ≠ 1 := by
      rw [calibrated ctx raw]
      exact lambdaTagWindow s ctx raw tag
    change evaluate (branch (reportsOne base) base (constantZero 2)) (ctx ::ᵥ raw ::ᵥ nil) =
      intrinsicWindow s ctx raw
    rw [evalBranch]
    have test : evaluate (reportsOne base) (ctx ::ᵥ raw ::ᵥ nil) = 0 := by
      have value : evaluate (reportsOne base) (ctx ::ᵥ raw ::ᵥ nil) =
          if evaluate base (ctx ::ᵥ raw ::ᵥ nil) =
            evaluate (literal 2 1) (ctx ::ᵥ raw ::ᵥ nil) then 1 else 0 :=
        equalityAt base (literal 2 1) (ctx ::ᵥ raw ::ᵥ nil)
      rw [value, literalEvaluation 2 1 (ctx ::ᵥ raw ::ᵥ nil), if_neg notOne]
    rw [if_pos test]
    exact calibrated ctx raw

#print axioms exact_LambdaClipWindowCalibrated

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaClipWindowNumericProofV2
