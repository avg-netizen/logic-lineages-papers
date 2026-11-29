module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectLookupNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxRootLeafOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof

/-! Frozen target SHA-256 5c7e3aa7a9200c008b26140602f10b99706fc3e1fd4c1fcf8b55f6db62299f3a. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectFrontProofV1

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
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1 (rawSelectLookupCheck)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupNumericProofV1 (exact_RawSelectLookupCheckNumeric)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskTargetsV2 (rawSelectPrefixMask)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskNumericProofV1 (exact_RawSelectPrefixMaskNumeric)

attribute [local irreducible] programGraph

theorem exact_SelectFrontLeafFit : SelectFrontLeafFit := by
  intro S K Ann old rules annFit fit tag q cert r fields shape
  have inherited := fit tag q cert r fields shape
  by_cases isSelect : tag = 2
  · subst tag
    rw [selectFrontLeaf,if_pos rfl,conjunctionEvaluation,inherited]
    cases hit : parts rules q r 2 fields with
    | false => rfl
    | true =>
      have lookup := exact_RawSelectLookupCheckNumeric S.entries (fixed S K).window.2 q cert r fields shape hit
      have prefixOK := exact_RawSelectPrefixMaskNumeric Ann K S.entries (fixed S K).window.2 q cert r fields
        annFit shape hit
      rw [conjunctionEvaluation,lookup,prefixOK] <;> rfl
  · simpa only [selectFrontLeaf,if_neg isSelect] using inherited

theorem exact_OpenAuxSelectFrontLeaf : OpenAuxSelectFrontLeaf := by
  intro Ann K old B α Γ q payload r held
  let L := selectFrontLeaf Ann K old
  let tape : Fin 3 → _ := ![q,payload,r]
  let goal := bit (L 2) tape
  have accepted : D B Γ goal := by
    apply optionGraphCases sourceIsAux tape goal
    · intro β j Δ keep rejected
      have original := renameInto held j Δ keep
      simp only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel] at original
      simp only [goal,bit,programRename,tripleInputsRename,sucRelabel,zRelabel,tape]
      have noAux : D B Δ (programGraph sourceIsAux z ![q.relabel j,payload.relabel j,r.relabel j]) :=
        by simpa only [tape,tripleInputsRename] using rejected
      exact zeroBranchElim sourceIsAux (L 2) (constantZero 3) (suc z) _ noAux
        (by simpa only [L,leafAtAuxiliary,show (2 : Nat) < 6 by decide,if_true] using original)
    · intro β j Δ n keep aux
      have original := renameInto held j Δ keep
      simp only [bit,programRename,tripleInputsRename,sucRelabel,zRelabel] at original
      have yes : D B Δ (programGraph sourceIsAux (suc n) ![q.relabel j,payload.relabel j,r.relabel j]) :=
        by simpa only [tape,tripleInputsRename] using aux
      have impossible := ID1Completion.InternalAcceptanceBranchProof.successorBranchElim
        sourceIsAux (L 2) (constantZero 3) (suc z) n _ yes
        (by simpa only [L,leafAtAuxiliary,show (2 : Nat) < 6 by decide,if_true] using original)
      have bad := ID1Completion.InternalControlGraphSupportProof.valueUnique (constantZero 3) (suc z) z _
        impossible (ID1Completion.InternalAcceptanceConjunctionProof.constantZeroValue _)
      exact bad.map (fun e => Derivation.explosion (ID1Completion.InternalTagArithmeticSupportProof.sucNeZeroApply e))
  have combined := conjunctionRecover (old 2) (conjunction rawSelectLookupCheck (rawSelectPrefixMask Ann K))
    tape (by simpa only [goal,L,bit,selectFrontLeaf,eq_self,if_true] using accepted)
  have checks := conjunctionRecover rawSelectLookupCheck (rawSelectPrefixMask Ann K) tape (andR combined)
  exact ⟨andL checks,andR checks⟩

#print axioms exact_SelectFrontLeafFit
#print axioms exact_OpenAuxSelectFrontLeaf

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectFrontProofV1
