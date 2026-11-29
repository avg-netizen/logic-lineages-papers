module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFinishTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCutBudgetProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonInsertProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFinishProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalApplicationSpinePrefixCoreProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFinishProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (weakStrictTrans)
open ID1Completion.InternalQuotientComparisonProof (zeroLessSuccessor)
open ID1Completion.InternalSquareRootArithmeticSupportProof (rightSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.SourceComputabilityCompletion.OriginalApplicationSpinePrefixCoreProof (successorLess)
open NumberedWindowInternalFunctionalRawRepackProof (exact_FunctionalRawRepackParser)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseParsedFoldSyntaxProof (positiveGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipOpenMemberConsProof (headMember)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1 (insertionCapTerm)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsProofV1 (exact_OpenStatInsertedCapBound)
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthRowsProofV1
  (exact_OpenPoolLengthNil exact_OpenPoolLengthCons)
open Paper16AccessibilityMilestoneWrappedJoinedContextCutBudgetProofV1 (exact_OpenContextSourceCutBudget)
open Paper16AccessibilityMilestoneWrappedJoinedContextFinishTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedContextSingletonInsertProofV1 (exact_OpenContextSingletonInsert)
open Paper16AccessibilityMilestoneWrappedJoinedStatFinishProofV1 (exact_OpenStatFinishMultiset)

attribute [local irreducible] programGraph

theorem exact_OpenContextFinishMultiset : OpenContextFinishMultiset := by
  intro C Q path Base s K i coordinate B α Γ ctx ty a b cap W F keys rows sourceRaw sourceScratch
    source target kept removed mappedSource mappedTarget sortedSource sortedTarget keptKeys removedKeys
    addedKeys leftKeys rightKeys rawAdded seed childBefore childAfter cert T x y G capRun budget
    parsed sourceMap rawBound srcRead dstRead cuts sortA sortB typedA typedB sourcePack targetPack
    keptPack removedPack remCell addCell rawAddCell boundBefore boundAfter childPath childPathBound
  obtain ⟨keyCaps⟩ := exact_OpenContextSourceCutBudget C Q Base s K B α Γ ctx cap sourceRaw
    sourceScratch mappedSource keptKeys removedKeys leftKeys kept removed keys parsed rawBound
    sourceMap cuts.sourcePermutation cuts.sourceAppend keptPack removedPack budget.keyBound
  have checkedRemoved : D B Γ (unary parser (suc removedKeys) removed) := by
    simpa only [positiveGraph,unary] using exact_FunctionalRawRepackParser removed removedKeys removedPack
  have member := headMember removedKeys childBefore z childBefore remCell ⟨refl childBefore⟩
  have rowBound := exact_OpenStatInsertedCapBound B α Γ ctx cap T F childAfter childBefore cert
    boundAfter boundBefore (rightSuccessor cert F childPathBound)
  have built := exact_OpenContextSingletonInsert path B α Γ seed rawAdded addedKeys removed removedKeys
    childBefore childAfter cert (insertionCapTerm cap ctx T F) rawAddCell addCell checkedRemoved member childPath rowBound
  have countRun := exact_OpenPoolLengthCons B α Γ rawAdded seed z z rawAddCell (exact_OpenPoolLengthNil B α Γ)
  have capPositive : D B Γ (ltF z cap) :=
    weakStrictTrans z sourceRaw cap ⟨zeroLessSuccessor sourceRaw⟩ rawBound
  have countFits := successorLess z cap capPositive
  exact exact_OpenStatFinishMultiset C path s K i coordinate B α Γ ctx ty a b cap W F keys rows
    source target kept removed mappedSource mappedTarget sortedSource sortedTarget keptKeys removedKeys
    addedKeys leftKeys rightKeys rawAdded (suc z) childBefore z capRun budget srcRead dstRead cuts
    sortA sortB typedA typedB sourcePack targetPack keptPack removedPack remCell countRun countFits
    ⟨Derivation.conjunctionLeft keyCaps⟩ ⟨Derivation.conjunctionRight keyCaps⟩ built

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFinishProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFinishProofV1.exact_OpenContextFinishMultiset
