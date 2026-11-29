module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyRankNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxRootLeafOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof

/-! Frozen target SHA-256 7df55c886c7a6288f5c03d2f0c365a2d04ba225f011e7ca737949a7b7edfafd6. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyFrontProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowCopyAlgorithm (copy)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowRootDispatchAlgorithm (parts)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1 (physicalCopyCheck)
open Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerNumericProofV1 (exact_CopyPhysicalCheckNumeric)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1 (physicalCopyRankMask)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankNumericProofV1 (exact_CopyPhysicalRankMaskNumeric)

attribute [local irreducible] programGraph

theorem exact_CopyFrontLeafFit : CopyFrontLeafFit := by
  intro S K old rules fit tag q cert r fields shape
  have inherited := fit tag q cert r fields shape
  by_cases isCopy : tag = 3
  · subst tag
    rw [copyFrontLeaf,if_pos rfl,conjunctionEvaluation,inherited]
    cases fields with
    | nil =>
      change (if (copy S.entries (fixed S K).window.2 q r).toNat = 1 ∧
          evaluate (conjunction physicalCopyCheck (physicalCopyRankMask S K)) (q ::ᵥ cert ::ᵥ r ::ᵥ nil) = 1
          then 1 else 0) = (copy S.entries (fixed S K).window.2 q r).toNat
      cases hit : copy S.entries (fixed S K).window.2 q r with
      | false => rfl
      | true =>
        rw [conjunctionEvaluation,exact_CopyPhysicalCheckNumeric _ _ q cert r hit,
          exact_CopyPhysicalRankMaskNumeric S K q cert r hit] <;> rfl
    | cons _ _ => rfl
  · simpa only [copyFrontLeaf,if_neg isCopy] using inherited

theorem exact_OpenAuxCopyFrontLeaf : OpenAuxCopyFrontLeaf := by
  intro S K old B α Γ q payload r held
  let L := copyFrontLeaf S K old
  let tape : Fin 3 → _ := ![q,payload,r]
  let goal := bit (L 3) tape
  have accepted : D B Γ goal := by
    apply optionGraphCases sourceIsAux tape goal
    · intro β j Δ keep rejected
      have original := renameInto held j Δ keep
      simp only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel] at original
      simp only [goal,bit,programRename,tripleInputsRename,sucRelabel,zRelabel,tape]
      have noAux : D B Δ (programGraph sourceIsAux z ![q.relabel j,payload.relabel j,r.relabel j]) :=
        by simpa only [tape,tripleInputsRename] using rejected
      exact zeroBranchElim sourceIsAux (L 3) (constantZero 3) (suc z) _ noAux
        (by simpa only [L,leafAtAuxiliary,show (3 : Nat) < 6 by decide,if_true] using original)
    · intro β j Δ n keep aux
      have original := renameInto held j Δ keep
      simp only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel] at original
      have yes : D B Δ (programGraph sourceIsAux (suc n) ![q.relabel j,payload.relabel j,r.relabel j]) :=
        by simpa only [tape,tripleInputsRename] using aux
      have impossible := ID1Completion.InternalAcceptanceBranchProof.successorBranchElim
        sourceIsAux (L 3) (constantZero 3) (suc z) n _ yes
        (by simpa only [L,leafAtAuxiliary,show (3 : Nat) < 6 by decide,if_true] using original)
      have bad := ID1Completion.InternalControlGraphSupportProof.valueUnique (constantZero 3) (suc z) z _
        impossible (ID1Completion.InternalAcceptanceConjunctionProof.constantZeroValue _)
      exact bad.map (fun e => Derivation.explosion (ID1Completion.InternalTagArithmeticSupportProof.sucNeZeroApply e))
  have combined := conjunctionRecover (old 3) (conjunction physicalCopyCheck (physicalCopyRankMask S K))
    tape (by simpa only [goal,L,bit,copyFrontLeaf,eq_self,if_true] using accepted)
  have checks := conjunctionRecover physicalCopyCheck (physicalCopyRankMask S K) tape (andR combined)
  exact ⟨andL checks,andR checks⟩

#print axioms exact_CopyFrontLeafFit
#print axioms exact_OpenAuxCopyFrontLeaf

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyFrontProofV1
