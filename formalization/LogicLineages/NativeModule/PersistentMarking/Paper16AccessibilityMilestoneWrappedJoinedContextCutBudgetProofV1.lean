module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCutBudgetTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPartitionCountsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepackCapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackEntriesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedCountProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatEntryBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPayloadCountProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountEquivalenceProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendListProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCutBudgetProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalApplicationValidityStackAppendListProof (appendZeroValue)
open ID1Completion.InternalControlGraphSupportProof (programRename emptyRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (weakStrictTrans)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename consTermRename)
open ID1Completion.InternalSquareRootArithmeticSupportProof (rightSuccessor orderRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc symm)
open ID1Completion.InternalUnpairArithmeticProof (leftWeakAdd)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (rightWeakAdd weakTrans)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCountEquivalenceProof (exact_LiteralEquivalenceReflexive exact_LiteralMemberReverse)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenChecks (exact_OpenScratchAppendMembership)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackEntriesProofV1
  (exact_OpenEntriesBelow entriesBelowUse entriesBelowRename)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1 (addressCapTerm)
open Paper16AccessibilityMilestoneCommonTupleStatPartitionCountsProofV1 (exact_OpenPartitionCountSum)
open Paper16AccessibilityMilestoneCommonTupleStatRepackCapProofV1 (exact_OpenBoundedRepackAtCap)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statTypeCap)
open Paper16AccessibilityMilestoneWrappedJoinedContextCutBudgetTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeProofV1 (addressLimitRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatEntryBoundsProofV1 (exact_OpenStatMappedEntryBounds)
open Paper16AccessibilityMilestoneWrappedJoinedStatMappedCountProofV1 (exact_OpenAddressSlotsCountBound)
open Paper16AccessibilityMilestoneWrappedJoinedStatPayloadCountProofV1 (exact_OpenStatParsedPayloadCountBound)
open Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1 (exact_OpenStatUnaryReports)

attribute [local irreducible] programGraph

theorem exact_OpenContextPartEntries : OpenContextPartEntries := by
  intro B α Γ takeRemoved s k r l cap known concat perm
  apply exact_OpenEntriesBelow B α Γ (if takeRemoved then r else k) cap
  intro β j Δ key keep member
  have count := renameInto perm j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at count
  have append := renameInto concat j Δ keep
  rw [appendRename] at append
  have bound := renameInto known j Δ keep
  rw [entriesBelowRename] at bound
  have inJoined := exact_OpenScratchAppendMembership B β Δ
    (k.relabel j) (r.relabel j) (l.relabel j) key append (by
      obtain ⟨inPart⟩ := member
      cases takeRemoved
      · exact ⟨orLeft inPart⟩
      · exact ⟨orRight inPart⟩)
  have inSource := exact_LiteralMemberReverse B β Δ (s.relabel j) (l.relabel j) key count inJoined
  exact entriesBelowUse (s.relabel j) (cap.relabel j) key bound inSource

theorem exact_OpenContextSourceCutBudget : OpenContextSourceCutBudget := by
  intro C Q Base s K L slots B α Γ ctx cap sourceRaw sourceScratch mappedSource kept removed joined
    rawKept rawRemoved keys parsed rawBound sourceMap perm concat keptPack removedPack budget
  let T : OTerm α := numeral (statTypeCap K)
  have whole := exact_OpenStatMappedEntryBounds C Q Base s K B α Γ true ctx cap sourceRaw sourceScratch
    z sourceScratch sourceScratch mappedSource parsed rawBound (appendZeroValue sourceScratch)
    (exact_LiteralEquivalenceReflexive B α Γ sourceScratch) sourceMap
  let inputs : Fin 4 → OTerm α := ![sourceScratch,mappedSource,kept,removed]
  apply exact_OpenStatUnaryReports 4 poolLength B α Γ inputs _
  intro β j Δ counts keep read
  let c := ctx.relabel j
  let N := cap.relabel j
  let A := sourceRaw.relabel j
  let R := sourceScratch.relabel j
  let S := mappedSource.relabel j
  let Ls := joined.relabel j
  let ks := kept.relabel j
  let rs := removed.relabel j
  let K' := addressCapTerm N c (numeral (statTypeCap K))
  have nRaw : D B Δ (unary poolLength (counts 0) R) := read 0
  have nMapped : D B Δ (unary poolLength (counts 1) S) := read 1
  have nKept : D B Δ (unary poolLength (counts 2) ks) := read 2
  have nRemoved : D B Δ (unary poolLength (counts 3) rs) := read 3
  have parser := renameInto parsed j Δ keep
  rw [unaryRename] at parser
  have physicalBound := renameInto rawBound j Δ keep
  rw [orderRename] at physicalBound
  have rawCountBound := exact_OpenStatParsedPayloadCountBound B β Δ A R (counts 0) parser nRaw
  have addr := renameInto sourceMap j Δ keep
  simp only [programRename,binaryInputsRename] at addr
  have mappedCountBound := exact_OpenAddressSlotsCountBound (guardedChildLeast Q L) (K.map encodeTy)
    B β Δ c R S (counts 0) (counts 1) addr nRaw nMapped
  have countCap := weakStrictTrans (counts 1) (counts 0) (suc N) mappedCountBound
    (weakStrictTrans (counts 0) A (suc N) rawCountBound (rightSuccessor A N physicalBound))
  have count := renameInto perm j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at count
  have append := renameInto concat j Δ keep
  rw [appendRename] at append
  obtain ⟨sum⟩ := exact_OpenPartitionCountSum B β Δ S Ls ks rs (counts 1) (counts 2) (counts 3)
    count append nMapped nKept nRemoved
  obtain ⟨lowerLeft⟩ := leftWeakAdd (body := B) (Gamma := Δ) (counts 2) (counts 3)
  obtain ⟨lowerRight⟩ := rightWeakAdd (body := B) (Gamma := Δ) (counts 2) (counts 3)
  have kCount := weakTrans (counts 2) (counts 1) N ⟨orderRight _ (congSuc (symm sum)) lowerLeft⟩ countCap
  have rCount := weakTrans (counts 3) (counts 1) N ⟨orderRight _ (congSuc (symm sum)) lowerRight⟩ countCap
  have entries := renameInto whole j Δ keep
  simp only [entriesBelowRename,addressLimitRename,numeralRename] at entries
  have keptEntries := exact_OpenContextPartEntries B β Δ false S ks rs Ls K' entries append count
  have removedEntries := exact_OpenContextPartEntries B β Δ true S ks rs Ls K' entries append count
  have keptCode := renameInto keptPack j Δ keep
  have removedCode := renameInto removedPack j Δ keep
  simp only [repackGraph,programRename,consTermRename,emptyRename] at keptCode removedCode
  have total := renameInto budget j Δ keep
  simp only [programRename,binaryInputsRename,addressLimitRename,numeralRename] at total
  obtain ⟨keptOK⟩ := exact_OpenBoundedRepackAtCap B β Δ ks K' (counts 2)
    (rawKept.relabel j) N (keys.relabel j) keptEntries nKept keptCode kCount total
  obtain ⟨removedOK⟩ := exact_OpenBoundedRepackAtCap B β Δ rs K' (counts 3)
    (rawRemoved.relabel j) N (keys.relabel j) removedEntries nRemoved removedCode rCount total
  simpa only [conjunctionRename,orderRename,sucRelabel] using
    Nonempty.intro (Derivation.conjunctionIntroduction keptOK removedOK)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCutBudgetProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCutBudgetProofV1.exact_OpenContextPartEntries
#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCutBudgetProofV1.exact_OpenContextSourceCutBudget
