module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawReattachTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicTypedGuardReturnProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawReattachProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open NumberedWindowInternalLiteralAtomicTypedGuardReturnProof (exact_OpenLiteralRawGuardReturnFromAtoms)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBoundedFallback (fallback)
open NumberedWindowInternalLiteralDualTypedRawProof
  (dualTypedRaw exact_OpenDualTypedRawIntro exact_OpenDualTypedRawAtoms)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalSparseTypedRawChecks (exact_OpenTypedRaw5)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawReattachTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenTypedStrictDualRawReattach : OpenTypedStrictDualRawReattach := by
  intro C s leaf Ann rawBase base rawT V T B α Γ ctx ty q w r P F A Z
    leftSyntax rightSyntax own sourceCovered targetCovered sourceStrict targetStrict
  let p := root (leafAtAuxiliary leaf)
  let other := fallback (lambdaFallback (headOther (typedConstructorFrames Ann)))
  obtain ⟨left⟩ := leftSyntax
  obtain ⟨right⟩ := rightSyntax
  obtain ⟨run⟩ := own
  obtain ⟨src⟩ := sourceCovered
  obtain ⟨dst⟩ := targetCovered
  obtain ⟨report⟩ := exact_OpenTypedRaw5 B P F A V α Γ ctx ty q w r
  have original := Derivation.implicationElimination (Derivation.conjunctionRight report)
    (Derivation.conjunctionIntroduction
      (Derivation.conjunctionIntroduction (Derivation.conjunctionIntroduction left right) run)
      (Derivation.conjunctionIntroduction src dst))
  have dual := exact_OpenDualTypedRawIntro p other A Z V ctx ty q w r ⟨original⟩ sourceStrict targetStrict
  exact exact_OpenLiteralRawGuardReturnFromAtoms (dualTypedRaw p other A Z V)
    (exact_OpenDualTypedRawAtoms p other A Z V) ctx ty q w r dual

#print axioms exact_OpenTypedStrictDualRawReattach
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawReattachProofV1
