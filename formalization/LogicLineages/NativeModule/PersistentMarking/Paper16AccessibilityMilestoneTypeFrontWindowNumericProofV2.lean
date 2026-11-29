module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

/-! Numeric proof of the frozen `TypeFrontCalibrated`
(`Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2`; Fable D2, 28 November 2026). Template:
`Paper16AccessibilityMilestoneVariableFrontWindowNumericProofV2`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneTypeFrontWindowNumericProofV2

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch constantZero)
open InternalAcceptanceCalibrationProof (evalBranch actualConjunctionEvaluation)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowFieldAlgorithm (unpackNode pack)
open NumberedWindowInternalSparseTypedRawTargets (packedWindow)
open NumberedWindowInternalAuxWindowMemoTargets
  (intrinsicWindow intrinsicType IntrinsicWindowCalibrated)
open NumberedWindowInternalCoverHeaderFieldsNumericProof (exact_CoverHeaderUnpackNode)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelope (run field cursor nodeGood applyUnary)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableResult)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2

private theorem onRawValue (P : Program 1) (ctx raw : Nat) :
    evaluate (onRaw P) (ctx ::ᵥ raw ::ᵥ nil) = run P raw := rfl

private theorem successorRun (n : Nat) : run .succ n = n + 1 := rfl

private theorem typeFieldValue {raw tag h : Nat} {tail : List Nat}
    (read : unpackNode raw = some (tag, h :: tail)) : run (field 0) raw = h := by
  rw [codeOfNode read]
  have outer := (headTailOfCell (cellAt tag (pack (h :: tail)))).2
  have inner : run cellHead (pack (h :: tail)) = h := (headTailOfCell (cellAt h (pack tail))).1
  change run (field 0) (NumberedWindowPairAlgorithm.pair tag (pack (h :: tail)) + 1) = h
  simp only [field, cursor, applyValue, outer, inner]

private theorem headerBits (tag arity n : Nat) :
    run (header tag arity) n = 0 ∨ run (header tag arity) n = 1 := by
  simp only [run, header, nodeGood]
  rw [actualConjunctionEvaluation]
  split <;> simp

/-- The replaced tail agrees with a calibrated leaf wherever the intrinsic type is field 0. -/
private theorem frontValue (s : Settings) (base : Program 2)
    (calibrated : IntrinsicWindowCalibrated s base) (ctx raw ty : Nat)
    (ann : intrinsicType raw = ty) (fieldVal : run (field 0) raw = ty) :
    evaluate (branch base (constantZero 2) variableResult) (ctx ::ᵥ raw ::ᵥ nil) =
      intrinsicWindow s ctx raw := by
  have resultValue : evaluate variableResult (ctx ::ᵥ raw ::ᵥ nil) = ty + 1 := by
    rw [variableResult, onRawValue, applyValue, fieldVal, successorRun]
  have zero : evaluate (constantZero 2) (ctx ::ᵥ raw ::ᵥ nil) = 0 := rfl
  rw [evalBranch, calibrated ctx raw, resultValue, zero]
  change (if (if packedWindow s ctx (intrinsicType raw) raw = true then intrinsicType raw + 1
      else 0) = 0 then 0 else ty + 1) =
    (if packedWindow s ctx (intrinsicType raw) raw = true then intrinsicType raw + 1 else 0)
  rw [ann]
  cases packedWindow s ctx ty raw <;> simp

private theorem boundType {raw ty i : Nat} (read : unpackNode raw = some (1, [ty, i])) :
    intrinsicType raw = ty := by
  change ((unpackNode raw).map (fun p => NumberedWindowAnnotationAlgorithm.termParts
    (NumberedWindowAnnotationAlgorithm.table raw) p.1 p.2)).getD 0 = ty
  rw [read]
  rfl

private theorem bottomType {raw ty : Nat} (read : unpackNode raw = some (3, [ty])) :
    intrinsicType raw = ty := by
  change ((unpackNode raw).map (fun p => NumberedWindowAnnotationAlgorithm.termParts
    (NumberedWindowAnnotationAlgorithm.table raw) p.1 p.2)).getD 0 = ty
  rw [read]
  rfl

theorem exact_TypeFrontCalibrated : TypeFrontCalibrated := by
  intro s base calibrated
  constructor
  · intro ctx raw
    change evaluate (branch (onRaw (header 1 2)) base
      (branch base (constantZero 2) variableResult)) (ctx ::ᵥ raw ::ᵥ nil) =
        intrinsicWindow s ctx raw
    rw [evalBranch, onRawValue]
    rcases headerBits 1 2 raw with zero | one
    · rw [if_pos zero]
      exact calibrated ctx raw
    · obtain ⟨fields, parse, len⟩ := (exact_CoverHeaderUnpackNode 1 2 raw).mp one
      rcases fields with _ | ⟨ty, _ | ⟨i, _ | ⟨extra, rest⟩⟩⟩ <;> simp at len
      rw [one, if_neg (by decide)]
      exact frontValue s base calibrated ctx raw ty (boundType parse) (typeFieldValue parse)
  · intro ctx raw
    change evaluate (branch (onRaw (header 3 1)) base
      (branch base (constantZero 2) variableResult)) (ctx ::ᵥ raw ::ᵥ nil) =
        intrinsicWindow s ctx raw
    rw [evalBranch, onRawValue]
    rcases headerBits 3 1 raw with zero | one
    · rw [if_pos zero]
      exact calibrated ctx raw
    · obtain ⟨fields, parse, len⟩ := (exact_CoverHeaderUnpackNode 3 1 raw).mp one
      rcases fields with _ | ⟨ty, _ | ⟨extra, rest⟩⟩ <;> simp at len
      rw [one, if_neg (by decide)]
      exact frontValue s base calibrated ctx raw ty (bottomType parse) (typeFieldValue parse)

#print axioms exact_TypeFrontCalibrated

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneTypeFrontWindowNumericProofV2
