module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementNumericFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomNumericProofV2

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalEqualityTestEvaluationProof (vectorOne)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (atSlot tape)
open NumberedWindowInternalFreshProbeDispatchProgram (compareNumbers)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (compareEvaluation compositeTwo)
open NumberedWindowInternalAtomicRefinementNumericFieldsProof (firstField)
open NumberedWindowInternalLiteralAtomicRawGuardProof (freeTest emitRawBottom freeCode bottomAtRaw)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard exact_LiteralRootGuard)
open NumberedWindowInternalCoverLambdaSyntaxRowTargets (TypeSyntaxCalibrated)
open NumberedWindowFieldAlgorithm (packNode unpackNode)
open NumberedWindowAtomicRawStep (freeRaw bottomRaw)
open NumberedWindowAtomicRawStepFieldProof (freeView bottomView freeAnnotation)
open NumberedWindowAddressAlgorithm (typeBit)
open NumberedWindowSyntaxAlgorithm (syntaxBits termNext termParts)
open NumberedWindowRootDispatchAlgorithm (parts fixed)
open Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomTargetsV2

private theorem freeBit (q : Nat) : run freeTest q = 0 ∨ run freeTest q = 1 := by
  unfold run freeTest NumberedWindowInternalSparsePathEnvelope.nodeGood
  rw [conjunctionEvaluation]
  split <;> simp

private theorem bottomAtFree (ty n r : Nat) :
    NumberedWindowMarkRootAlgorithm.bottom (freeRaw ty n) r =
      (typeBit ty && (r == bottomRaw ty)) := by
  have typedFree : (syntaxBits (freeRaw ty n)).1 = typeBit ty := by
    simp only [syntaxBits,termNext,freeView,Option.any_some,termParts]
  have typedBottom : (syntaxBits (bottomRaw ty)).1 = typeBit ty := by
    simp only [syntaxBits,termNext,bottomView,Option.any_some,termParts]
  have different : freeRaw ty n ≠ bottomRaw ty := by
    intro e
    have same := congrArg unpackNode e
    rw [freeView,bottomView] at same
    cases same
  unfold NumberedWindowMarkRootAlgorithm.bottom NumberedWindowMarkRootAlgorithm.guarded
  rw [freeAnnotation,← bottomRaw,typedFree]
  by_cases same : r = bottomRaw ty
  · subst r
    rw [typedBottom]
    simp [different]
  · have left : (r == bottomRaw ty) = false :=
      Bool.eq_false_iff.mpr (fun h => same (beq_iff_eq.mp h))
    have right : (bottomRaw ty == r) = false :=
      Bool.eq_false_iff.mpr (fun h => same (beq_iff_eq.mp h).symm)
    simp [left,right]

private theorem checkAtFree (T : Program 1) (fit : TypeSyntaxCalibrated T)
    (ty n cert r : Nat) (fs : List Nat) (payload : unpackNode cert = some (7,fs)) :
    evaluate (freeBottomLeaf T) (tape (freeRaw ty n) cert r) =
      (parts (fixed [] []) (freeRaw ty n) r 7 fs).toNat := by
  let xs := tape (freeRaw ty n) cert r
  have typeOut : evaluate (.composition T ![frameSlot 0 0]) xs =
      (typeBit ty).toNat := by
    change evaluate T (List.Vector.ofFn (fun i : Fin 1 => evaluate ((![frameSlot 0 0] : Fin 1 → Program 3) i) xs)) = _
    rw [vectorOne]
    change run T (evaluate (frameSlot 0 0) xs) = _
    have read : evaluate (frameSlot 0 0) xs = ty := by
      rw [frameSlot,atSlot]
      exact firstField 0 ty [n]
    rw [read,fit]
  have tested : evaluate (.composition compareNumbers ![.projection 2,onRaw emitRawBottom 0]) xs =
      if r = bottomRaw ty then 1 else 0 := by
    change evaluate (.composition compareNumbers
      (Fin.cons (.projection 2) (Fin.cons (onRaw emitRawBottom 0) Fin.elim0))) xs = _
    rw [compositeTwo,atSlot]
    change evaluate compareNumbers (r ::ᵥ run emitRawBottom (freeRaw ty n) ::ᵥ nil) = _
    rw [show run emitRawBottom (freeRaw ty n) = bottomRaw ty from bottomAtRaw 0 ty [n]]
    exact compareEvaluation r (bottomRaw ty)
  change evaluate (freeBottomLeaf T) xs = _
  cases fs with
  | nil =>
    have gate := (exact_LiteralRootGuard 7 0 (freeRaw ty n) cert r).2 ⟨[],payload,rfl⟩
    change evaluate (guard 7 0) xs = 1 at gate
    simp only [freeBottomLeaf,conjunctionEvaluation,gate,typeOut,tested,parts,fixed,bottomAtFree]
    by_cases same : r = bottomRaw ty
    · subst r
      cases typeBit ty <;> simp
    · have off : (r == bottomRaw ty) = false :=
        Bool.eq_false_iff.mpr (fun h => same (beq_iff_eq.mp h))
      cases typeBit ty <;> simp [same,off]
  | cons k ks =>
    have gate : evaluate (guard 7 0) xs ≠ 1 := by
      intro ok
      obtain ⟨ws,same,len⟩ := (exact_LiteralRootGuard 7 0 (freeRaw ty n) cert r).1 ok
      rw [payload] at same
      have eq := (Prod.mk.inj (Option.some.inj same)).2
      rw [← eq] at len
      simp at len
    simp [freeBottomLeaf,conjunctionEvaluation,gate,parts]

theorem exact_FreeBottomFrontFit : FreeBottomFrontFit := by
  intro T cal xs heads leaves original tag q cert r fs decoded
  by_cases atSeven : tag = 7
  · subst tag
    rw [freeBottomFront,if_pos rfl,evalBranch,atSlot]
    change (if run freeTest q = 0 then evaluate (leaves 7) (tape q cert r)
      else evaluate (freeBottomLeaf T) (tape q cert r)) =
        (parts (fixed xs heads) q r 7 fs).toNat
    rcases freeBit q with absent | present
    · rw [if_pos absent]
      exact original 7 q cert r fs decoded
    · have nonzero : run freeTest q ≠ 0 := by rw [present]; decide
      rw [if_neg nonzero]
      obtain ⟨ty,n,rfl⟩ := (freeCode q).1 present
      cases fs with
      | nil => exact checkAtFree T cal ty n cert r [] decoded
      | cons k ks => exact checkAtFree T cal ty n cert r (k::ks) decoded
  · rw [freeBottomFront,if_neg atSeven]
    exact original tag q cert r fs decoded

#print axioms exact_FreeBottomFrontFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomNumericProofV2

