module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextualOpeningTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorRootProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesSupportV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextualOpeningProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralAtomicAddressReportProof (renameAddress)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparseRawTick (rootTest)
open Paper16AccessibilityMilestoneCommonTupleConstructorRootProofV1 (exact_HeaderSourceHeadCellCases)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchProofV1
  (exact_OpenTypedStrictDualRawReports exact_OpenTypedConstructorOwnCases)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtErase)
open Paper16AccessibilityMilestoneConstructorStepRawCasesSupportV1
  (renameReports renameFacts fiveInputsRename threeInputsRename)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL)
open Paper16AccessibilityMilestoneCommonTupleContextualOpeningTargetsV1
attribute [local irreducible] programGraph

set_option maxHeartbeats 1200000 in
theorem exact_OpenOriginalContextualFrame : OpenOriginalContextualFrame := by
  intro S K W A c P Co Qr C0 W0 C s L1 leaf Ann rawBase base rawT V T old Own
    headEq leastEq rawEq τ α Γ ctx ty q w r src dst goal reports facts notRoot use
  let B := sourceBody A.presentation c
  apply exact_HeaderSourceHeadCellCases S K W A c P L1 headEq leastEq α Γ ctx ty q src goal
    facts.carried facts.head reports.before
  intro β j Δ h keep allowed header
  have edge := renameReports reports j Δ keep
  have source := renameFacts facts j Δ keep
  rw [renameAddress] at source
  have selected := edge.raw
  rw [rawEq] at selected
  have oldRaw := exact_ExtErase S K C0 A.contextGuard A.typeGuard A.scalar W0 A.least (chosenH A.probes W)
    Qr old B β Δ (ctx.relabel j) (ty.relabel j) (q.relabel j) (w.relabel j) (r.relabel j) selected
  have reads := exact_OpenTypedStrictDualRawReports C s leaf Ann rawBase base rawT V T B β Δ
    (ctx.relabel j) (ty.relabel j) (q.relabel j) (w.relabel j) (r.relabel j) oldRaw
  let Root := atomicRoot (root (leafAtAuxiliary leaf))
  apply exact_OpenTypedConstructorOwnCases Root Ann h allowed B β Δ
    (q.relabel j) (w.relabel j) (r.relabel j) (goal.relabel j) header (andL (andL reads))
  · intro γ k Ω stay rooted _call
    have off := renameInto notRoot j Δ keep
    simp only [programRename,threeInputsRename,zRelabel] at off
    have zero := renameInto off k Ω stay
    simp only [programRename,threeInputsRename,zRelabel] at zero
    obtain ⟨impossible⟩ := valueUnique rootTest (suc z) z
      ![(q.relabel j).relabel k,(w.relabel j).relabel k,(r.relabel j).relabel k] rooted zero
    exact ⟨Derivation.explosion (sucNeZeroApply impossible)⟩
  · intro tag head arity slot kept γ k Ω a child b kind stay witness fields pair read smaller childOwn
    let m := k ∘ j
    have retained (f : Formula α) (mem : f ∈ Γ) : f.relabel m ∈ Ω := by
      simpa only [m,formulaRelabelComposition] using stay _ (keep f mem)
    have edgeHere := renameReports edge k Ω stay
    have sourceHere := renameFacts source k Ω stay
    rw [renameAddress] at sourceHere
    have inherited := renameInto oldRaw k Ω stay
    simp only [programRename,fiveInputsRename,sucRelabel,zRelabel] at inherited
    have result := use tag head arity slot kept γ m Ω a child b kind retained
      (by simpa only [m,Term.relabel_relabel] using edgeHere)
      (by simpa only [m,Term.relabel_relabel] using sourceHere)
      (by simpa only [m,Term.relabel_relabel] using inherited)
      (by simpa only [m,Term.relabel_relabel] using witness)
      (by simpa only [m,Term.relabel_relabel] using fields)
      (by simpa only [m,Term.relabel_relabel] using pair)
      (by simpa only [m,Term.relabel_relabel] using read)
      (by simpa only [m,Term.relabel_relabel] using smaller) childOwn
    simpa only [m,formulaRelabelComposition] using result
#print axioms exact_OpenOriginalContextualFrame
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextualOpeningProofV1
