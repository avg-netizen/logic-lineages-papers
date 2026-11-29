module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPartitionBudgetTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPartitionCountsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepackCapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatEntryBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedCountProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPayloadCountProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof

/-! Frozen 91628f3c. Each exact key repack retains its real mapped count and
the actual added physical count is available for the insertion scan. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPartitionBudgetProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (weakStrictTrans)
open ID1Completion.InternalSquareRootArithmeticSupportProof (rightSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1 (addressCapTerm)
open Paper16AccessibilityMilestoneCommonTupleStatPartitionCountsProofV1 (exact_OpenPartitionCountBounds)
open Paper16AccessibilityMilestoneCommonTupleStatRepackCapProofV1 (exact_OpenBoundedRepackAtCap)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statTypeCap)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatBudgetScopeProofV1 (addressLimitRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatEntryBoundsProofV1 (exact_OpenStatMappedEntryBounds)
open Paper16AccessibilityMilestoneWrappedJoinedStatMappedCountProofV1 (exact_OpenAddressSlotsCountBound)
open Paper16AccessibilityMilestoneWrappedJoinedStatPartitionBudgetTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatPayloadCountProofV1 (exact_OpenStatParsedPayloadCountBound)
open Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1 (exact_OpenStatUnaryReports)

attribute [local irreducible] programGraph

private theorem finOne {α : Type} (a : OTerm α) :
    (Fin.cons a Fin.elim0 : Fin 1 → OTerm α) = ![a] := by
  funext i
  exact Fin.cases rfl (fun q => Fin.elim0 q) i

private theorem finTwo {α : Type} (a b : OTerm α) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun q => Fin.elim0 q)) i

set_option maxHeartbeats 1000000 in
theorem exact_OpenStatPartitionBudget : OpenStatPartitionBudget := by
  intro C Q Base s K L G B α Γ ctx cap keys baseRaw targetRaw kept removed added src dst ks rs ads left right
    mapped sorted packed goal reads bags streams baseBound targetBound budget use
  let inputs : Fin 7 → OTerm α := ![src,dst,ks,rs,ads,mapped 2,mapped 3]
  apply exact_OpenStatUnaryReports 7 poolLength B α Γ inputs goal
  intro β j Δ counts keep run
  let C' := cap.relabel j
  let c := ctx.relabel j
  let b := baseRaw.relabel j
  let t := targetRaw.relabel j
  let ks' := ks.relabel j
  let rs' := rs.relabel j
  let ads' := ads.relabel j
  let kt := (mapped 2).relabel j
  let rt := (mapped 3).relabel j
  let T : OTerm β := numeral (statTypeCap K)
  have sourceCount : D B Δ (unary poolLength (counts 0) (src.relabel j)) := run 0
  have targetCount : D B Δ (unary poolLength (counts 1) (dst.relabel j)) := run 1
  have keptCount : D B Δ (unary poolLength (counts 2) ks') := run 2
  have removedCount : D B Δ (unary poolLength (counts 3) rs') := run 3
  have addedCount : D B Δ (unary poolLength (counts 4) ads') := run 4
  have keptKeyCount : D B Δ (unary poolLength (counts 5) kt) := run 5
  have removedKeyCount : D B Δ (unary poolLength (counts 6) rt) := run 6
  have sourceRead := renameInto reads.source j Δ keep
  have targetRead := renameInto reads.targetList j Δ keep
  rw [unaryRename] at sourceRead targetRead
  have leftRun := renameInto reads.leftAppend j Δ keep
  have rightRun := renameInto reads.rightAppend j Δ keep
  rw [appendRename] at leftRun rightRun
  have x := renameInto bags.sourcePermutation j Δ keep
  have y := renameInto bags.targetPermutation j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at x y
  have before := renameInto baseBound j Δ keep
  have after := renameInto targetBound j Δ keep
  rw [orderRename] at before after
  have ns := exact_OpenStatParsedPayloadCountBound B β Δ b (src.relabel j) (counts 0) sourceRead sourceCount
  have nt := exact_OpenStatParsedPayloadCountBound B β Δ t (dst.relabel j) (counts 1) targetRead targetCount
  have bounded := exact_OpenPartitionCountBounds B β Δ (src.relabel j) (dst.relabel j)
    (left.relabel j) (right.relabel j) ks' rs' ads' (counts 0) (counts 1) (counts 2) (counts 3) (counts 4) C'
    x y leftRun rightRun sourceCount targetCount keptCount removedCount addedCount
    (weakStrictTrans (counts 0) b (suc C') ns (rightSuccessor b C' before))
    (weakStrictTrans (counts 1) t (suc C') nt (rightSuccessor t C' after))
  let F := addressSlots G (K.map encodeTy)
  have keptMap : D B Δ (programGraph F kt ![ks',c]) := by
    simpa only [graph2,finTwo,programRename,binaryInputsRename,F,ks',kt,c] using
      renameInto streams.slots.kept j Δ keep
  have removedMap : D B Δ (programGraph F rt ![rs',c]) := by
    simpa only [graph2,finTwo,programRename,binaryInputsRename,F,rs',rt,c] using
      renameInto streams.slots.removed j Δ keep
  have kCount := exact_OpenAddressSlotsCountBound G (K.map encodeTy) B β Δ c ks' kt (counts 2) (counts 5)
    keptMap keptCount keptKeyCount
  have rCount := exact_OpenAddressSlotsCountBound G (K.map encodeTy) B β Δ c rs' rt (counts 3) (counts 6)
    removedMap removedCount removedKeyCount
  have kBelow := exact_OpenStatMappedEntryBounds C Q Base s K B β Δ false c C' b (src.relabel j) ks' rs'
    (left.relabel j) kt sourceRead before leftRun x keptMap
  have rBelow := exact_OpenStatMappedEntryBounds C Q Base s K B β Δ true c C' b (src.relabel j) ks' rs'
    (left.relabel j) rt sourceRead before leftRun x removedMap
  have kp := renameInto streams.keptRepack j Δ keep
  have rp := renameInto streams.removedRepack j Δ keep
  rw [unaryRename] at kp rp
  have kPack : D B Δ (repackGraph ((packed 2).relabel j) kt) := by
    simpa only [repackGraph,unary,finOne,kt] using kp
  have rPack : D B Δ (repackGraph ((packed 3).relabel j) rt) := by
    simpa only [repackGraph,unary,finOne,rt] using rp
  have actual := renameInto budget j Δ keep
  simp only [programRename,binaryInputsRename,addressLimitRename,numeralRename] at actual
  have kBound := exact_OpenBoundedRepackAtCap B β Δ kt (addressCapTerm C' c T) (counts 5)
    ((packed 2).relabel j) C' (keys.relabel j) kBelow keptKeyCount kPack
    (weakStrictTrans (counts 5) (counts 2) (suc C') kCount (andL bounded)) actual
  have rBound := exact_OpenBoundedRepackAtCap B β Δ rt (addressCapTerm C' c T) (counts 6)
    ((packed 3).relabel j) C' (keys.relabel j) rBelow removedKeyCount rPack
    (weakStrictTrans (counts 6) (counts 3) (suc C') rCount (andL (andR bounded))) actual
  exact use β j Δ (counts 4) keep addedCount (andR (andR bounded)) kBound rBound

#print axioms exact_OpenStatPartitionBudget

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPartitionBudgetProofV1
