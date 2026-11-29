module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedChildOwnProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsRootProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicRawGuardOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open NumberedWindowInternalLiteralAtomicRawGuardOpenProof (exact_OpenLiteralAtomicRawUnderlying)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot atomicFallback)
open NumberedWindowInternalLiteralAuxFallback (auxiliaryFallback)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBoundedFallback (fallback)
open NumberedWindowInternalLiteralDualTypedRawProof (dualTypedRaw exact_OpenDualTypedRawEndpoints)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseTypedRawChecks (exact_OpenTypedRaw5)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneConstructorRuleRowsRootProofV1 (exact_ConstructorOwnCases)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedChildOwnProofV1 (exact_OpenInstalledTypedChildOwn)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenTypedConstructorOwnCases : OpenTypedConstructorOwnCases := by
  intro P Ann h kind B α Γ q w r goal F head held rooted contextual
  apply exact_ConstructorOwnCases P F h kind B α Γ q w r goal head held rooted
  intro β j Δ n keep report first own
  have head' := renameInto head j Δ keep
  rw [unaryRename,numeralRename] at head'
  apply exact_OpenInstalledTypedChildOwn P Ann B β Δ h (q.relabel j) (w.relabel j) (r.relabel j)
    n (goal.relabel j) kind head' report first own
  intro tag rtag arity slot kept γ k Ω a kid b family stay witness fields pair childCode smaller run
  let rename := k ∘ j
  have retains (φ : Formula α) (mem : φ ∈ Γ) : φ.relabel rename ∈ Ω := by
    simpa only [rename,formulaRelabelComposition] using stay _ (keep φ mem)
  have conclusion := contextual tag rtag arity slot kept γ rename Ω a kid b family retains
    (by simpa only [rename,Term.relabel_relabel] using witness)
    (by simpa only [rename,Term.relabel_relabel] using fields)
    (by simpa only [rename,Term.relabel_relabel] using pair)
    (by simpa only [rename,Term.relabel_relabel] using childCode)
    (by simpa only [rename,Term.relabel_relabel] using smaller) run
  simpa only [rename,formulaRelabelComposition] using conclusion

theorem exact_OpenTypedStrictDualRawReports : OpenTypedStrictDualRawReports := by
  intro C s leaf Ann rawBase base rawT V T B α Γ ctx ty q w r P F A Z held
  let p := root (leafAtAuxiliary leaf)
  let other := fallback (lambdaFallback (headOther (typedConstructorFrames Ann)))
  have opened := exact_OpenLiteralAtomicRawUnderlying (dualTypedRaw p other A Z V) ![ctx,ty,q,w,r] held
  obtain ⟨both⟩ := exact_OpenDualTypedRawEndpoints p other A Z V ctx ty q w r opened
  obtain ⟨conditions⟩ := exact_OpenTypedRaw5 B P F A V α Γ ctx ty q w r
  have left := Derivation.implicationElimination (Derivation.conjunctionLeft conditions)
    (Derivation.conjunctionLeft both)
  have run := Derivation.conjunctionRight (Derivation.conjunctionLeft left)
  exact ⟨Derivation.conjunctionIntroduction (Derivation.conjunctionIntroduction run
    (Derivation.conjunctionRight left)) (Derivation.conjunctionRight both)⟩

#print axioms exact_OpenTypedConstructorOwnCases
#print axioms exact_OpenTypedStrictDualRawReports
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchProofV1
