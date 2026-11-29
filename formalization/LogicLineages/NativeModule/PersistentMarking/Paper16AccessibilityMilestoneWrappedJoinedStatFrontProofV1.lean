module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatShapeNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxRootLeafOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof

/-! Frozen target SHA-256 9b4972e86f37b6a3f379486e82ebe7c9a4f86f3855fe9a0094de136d3a2822ee. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFrontProofV1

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
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralAuxFallback (sourceIsAux)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowRootDispatchAlgorithm (parts)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1 (rawStatShapeCheck)
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeNumericProofV1 (exact_RawStatShapeCheckNumeric)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (rawStatBagsCheck)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsNumericProofV1 (exact_RawStatBagsCheckNumeric)

attribute [local irreducible] programGraph

theorem exact_StatFrontLeafFit : StatFrontLeafFit := by
  intro S K old rules fit tag q cert r fields shape
  have inherited := fit tag q cert r fields shape
  by_cases isStat : tag = 4
  · subst tag
    rw [statFrontLeaf,if_pos rfl,conjunctionEvaluation,inherited]
    cases hit : parts rules q r 4 fields with
    | false => rfl
    | true =>
      have shapeOK := exact_RawStatShapeCheckNumeric S.entries (fixed S K).window.2 q cert r fields shape hit
      have bagsOK := exact_RawStatBagsCheckNumeric S.entries (fixed S K).window.2 q cert r fields shape hit
      rw [conjunctionEvaluation,shapeOK,bagsOK] <;> rfl
  · simpa only [statFrontLeaf,if_neg isStat] using inherited

theorem exact_OpenAuxStatFrontLeaf : OpenAuxStatFrontLeaf := by
  intro old B α Γ q payload r held
  let L := statFrontLeaf old
  let tape : Fin 3 → _ := ![q,payload,r]
  let goal := bit (L 4) tape
  have accepted : D B Γ goal := by
    apply optionGraphCases sourceIsAux tape goal
    · intro β j Δ keep rejected
      have original := renameInto held j Δ keep
      simp only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel] at original
      simp only [goal,bit,programRename,tripleInputsRename,sucRelabel,zRelabel,tape]
      have noAux : D B Δ (programGraph sourceIsAux z ![q.relabel j,payload.relabel j,r.relabel j]) :=
        by simpa only [tape,tripleInputsRename] using rejected
      exact zeroBranchElim sourceIsAux (L 4) (constantZero 3) (suc z) _ noAux
        (by simpa only [L,leafAtAuxiliary,show (4 : Nat) < 6 by decide,if_true] using original)
    · intro β j Δ n keep aux
      have original := renameInto held j Δ keep
      simp only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel] at original
      have yes : D B Δ (programGraph sourceIsAux (suc n) ![q.relabel j,payload.relabel j,r.relabel j]) :=
        by simpa only [tape,tripleInputsRename] using aux
      have impossible := ID1Completion.InternalAcceptanceBranchProof.successorBranchElim
        sourceIsAux (L 4) (constantZero 3) (suc z) n _ yes
        (by simpa only [L,leafAtAuxiliary,show (4 : Nat) < 6 by decide,if_true] using original)
      have bad := ID1Completion.InternalControlGraphSupportProof.valueUnique (constantZero 3) (suc z) z _
        impossible (ID1Completion.InternalAcceptanceConjunctionProof.constantZeroValue _)
      exact bad.map (fun e => Derivation.explosion (ID1Completion.InternalTagArithmeticSupportProof.sucNeZeroApply e))
  have combined := conjunctionRecover (old 4) (conjunction rawStatShapeCheck rawStatBagsCheck)
    tape (by simpa only [goal,L,bit,statFrontLeaf,eq_self,if_true] using accepted)
  have checks := conjunctionRecover rawStatShapeCheck rawStatBagsCheck tape (andR combined)
  exact ⟨andL checks,andR checks⟩

#print axioms exact_StatFrontLeafFit
#print axioms exact_OpenAuxStatFrontLeaf

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFrontProofV1
