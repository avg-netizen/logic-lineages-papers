module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSlotFitProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsFitProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptanceCalibrationProof (actualConjunctionEvaluation)
open ID1Completion.InternalApplicationCertificateConstructors (leftOf rightOf)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalRawListRecursionEvaluationProof (actualRawListRecursionEvaluation foldedValue)
open ID1Completion.InternalUnpairEvaluationProof (exactUnpairEvaluation)
open NumberedMultisetNumericSupportProof (numbersRoundTrip)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (vectorThree vectorOne)
open NumberedWindowLexicalAlgorithm (holds)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSlotFitProofV1 (exact_PhysicalLexicalSlotFit)

attribute [local irreducible] slotCheck

private theorem entryReport (ctx : List Nat) (index ty tail : Nat) :
    evaluate requirementSlot (Nat.pair index ty ::ᵥ tail ::ᵥ pack ctx ::ᵥ nil) =
      if ctx[index]? = some ty then 1 else 0 := by
  let xs := Nat.pair index ty ::ᵥ tail ::ᵥ pack ctx ::ᵥ nil
  have left : evaluate (leftOf (.projection 0)) xs = index := by
    change evaluate ID1Completion.InternalUnpair.left
      (List.Vector.ofFn fun _ : Fin 1 => Nat.pair index ty) = index
    rw [vectorOne,(exactUnpairEvaluation _).1,Nat.unpair_pair]
  have right : evaluate (rightOf (.projection 0)) xs = ty := by
    change evaluate ID1Completion.InternalUnpair.right
      (List.Vector.ofFn fun _ : Fin 1 => Nat.pair index ty) = ty
    rw [vectorOne,(exactUnpairEvaluation _).2,Nat.unpair_pair]
  change evaluate requirementSlot xs = _
  rw [requirementSlot,evaluate,vectorThree]
  change evaluate slotCheck (evaluate (leftOf (.projection 0)) xs ::ᵥ pack ctx ::ᵥ
    evaluate (rightOf (.projection 0)) xs ::ᵥ nil) = _
  rw [left,right]
  exact exact_PhysicalLexicalSlotFit ctx index ty

private theorem evalFold (ctx : List Nat) (req : List (Nat × Nat)) :
    (req.map fun p => Nat.pair p.1 p.2).foldr
      (fun entry rest => evaluate requirementStep (entry ::ᵥ rest ::ᵥ pack ctx ::ᵥ nil)) 1 =
      if holds (fun i => ctx[i]?) (true,req) then 1 else 0 := by
  induction req with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨i,ty⟩
    simp only [List.map_cons,List.foldr_cons]
    rw [ih,requirementStep,actualConjunctionEvaluation,entryReport]
    change (if (if ctx[i]? = some ty then 1 else 0) = 1 ∧
      (if holds (fun j => ctx[j]?) (true,tail) then 1 else 0) = 1 then 1 else 0) = _
    simp only [holds,Bool.true_and,List.all_cons]
    by_cases mem : ctx[i]? = some ty
    · have good : (ctx[i]? == some ty) = true := beq_iff_eq.mpr mem
      rw [if_pos mem,good]
      cases tail.all (fun p => ctx[p.1]? == some p.2) <;> rfl
    · have bad : (ctx[i]? == some ty) = false :=
        Bool.eq_false_iff.mpr (fun yes => mem (beq_iff_eq.mp yes))
      rw [if_neg mem,bad] <;> rfl

theorem exact_PhysicalLexicalRequirementsFit : LexicalRequirementsFit := by
  intro ctx req
  unfold requirementCheck
  rw [actualRawListRecursionEvaluation]
  change foldedValue (constantOne 1) requirementStep (pack ctx ::ᵥ nil) (requirementCode req) = _
  rw [foldedValue,requirementCode,numbersRoundTrip]
  exact evalFold ctx req

#print axioms exact_PhysicalLexicalRequirementsFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsFitProofV1
