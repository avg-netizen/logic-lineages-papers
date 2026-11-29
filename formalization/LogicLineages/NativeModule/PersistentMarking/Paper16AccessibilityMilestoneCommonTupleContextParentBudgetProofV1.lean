module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextParentBudgetTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatEndpointCapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextParentBudgetProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open NumberedWindowInternalLiteralAtomicAddressReportProof (renameAddress)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneCommonTupleStatEndpointCapProofV1 (exact_OpenActualStatEndpointCap)
open Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeProofV1 (exact_OpenStatBudgetReports)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statTypeCap)
open Paper16AccessibilityMilestoneCommonTupleContextParentBudgetTargetsV1
attribute [local irreducible] programGraph

theorem exact_OpenActualContextParentBudget : OpenActualContextParentBudget := by
  intro s X base T V TV baseM K C Base L B α Γ ctx ty q r src dst goal before after use
  apply exact_OpenActualStatEndpointCap s X base T V TV baseM B α Γ ctx ty q r src dst goal before after
  intro β j Δ cap keep qcap rcap owner
  apply exact_OpenStatBudgetReports B β Δ cap (ctx.relabel j) (numeral (statTypeCap K)) (goal.relabel j)
  intro γ k Ω W pathFuel keys rows stay budget
  let m := k ∘ j
  have retained (f : Formula α) (mem : f ∈ Γ) : f.relabel m ∈ Ω := by
    simpa only [m,formulaRelabelComposition] using stay _ (keep f mem)
  have qHere := renameInto qcap k Ω stay
  have rHere := renameInto rcap k Ω stay
  simp only [orderRename,Term.relabel_relabel] at qHere rHere
  have ownerHere := renameInto owner k Ω stay
  simp only [programRename,binaryInputsRename,renameAddress,Term.relabel_relabel] at ownerHere
  have budgetHere := budget
  simp only [Term.relabel_relabel,numeralRename] at budgetHere
  have result := use γ m Ω (cap.relabel k) W pathFuel keys rows retained qHere rHere ownerHere budgetHere
  simpa only [m,formulaRelabelComposition] using result

#print axioms exact_OpenActualContextParentBudget
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextParentBudgetProofV1
