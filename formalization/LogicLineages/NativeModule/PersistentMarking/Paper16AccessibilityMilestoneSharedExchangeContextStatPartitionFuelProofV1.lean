module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatPartitionFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextTagOffsetProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPartitionCountsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackEntriesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCutBudgetProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPayloadCountProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawRepackInverseProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunLiftOwnProof

/-! Frozen target 9a55728db0e88ed0c26ac1b153beb6b23223546c5d645d9f71b29690e4bf87b4. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatPartitionFuelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight rightSuccessor strictTrans strictWeakTrans)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc refl symm)
open ID1Completion.InternalUnpairArithmeticProof (leftWeakAdd)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (rightWeakAdd weakTrans)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFunctionalRawRepackInverseProof (exact_FunctionalRawRepackOfParser)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawRunLiftOwnProof (headLess tailLess)
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1 (entriesBelow)
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackEntriesProofV1 (exact_OpenEntriesBelow)
open Paper16AccessibilityMilestoneCommonTupleStatPartitionCountsProofV1 (exact_OpenPartitionCountSum)
open Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundProofV2 (exact_ParserMemberBound)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1 (successorCount)
open Paper16AccessibilityMilestoneSharedExchangeContextTagOffsetProofV1
open Paper16AccessibilityMilestoneSharedExchangeContextStatPartitionFuelTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedContextCutBudgetProofV1 (exact_OpenContextPartEntries)
open Paper16AccessibilityMilestoneWrappedJoinedStatPayloadCountProofV1 (exact_OpenStatParsedPayloadCountBound)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem spineField (fields : List (OTerm α)) (x : OTerm α) (present : x ∈ fields) :
    D B Γ (ltF x (packedBody fields)) := by
  induction fields with
  | nil => simp at present
  | cons head tail ih =>
    obtain same | rest := List.mem_cons.mp present
    · subst head
      exact headLess x (packedBody tail)
    · exact strictTrans x (packedBody tail) (packedBody (head :: tail))
        (ih rest) (tailLess head (packedBody tail))

private theorem successorCountBound (n m : Nat) (t : OTerm α) (h : n ≤ m) :
    D B Γ (ltF (successorCount n t) (suc (successorCount m t))) := by
  induction h with
  | refl => exact ⟨equalToNext (refl _)⟩
  | @step m _ ih =>
    exact weakTrans (successorCount n t) (successorCount m t) (successorCount (m+1) t) ih
      (rightSuccessor _ _ ⟨equalToNext (refl _)⟩)

private theorem rawCountGap (tag : Nat) (fields : List (OTerm α))
    (raw arg scratch count n : OTerm α) (margin : 8 ≤ tag + tag + 1)
    (field : arg ∈ fields)
    (shape : D B Γ (eqn raw (rawCons (numeral tag) (packedBody fields))))
    (parsed : D B Γ (unary parsedPayload scratch arg))
    (counted : D B Γ (unary poolLength count scratch))
    (large : D B Γ (ltF raw (suc n))) :
    D B Γ (ltF (successorCount 8 count) (suc n)) := by
  let t := packedBody fields
  let node := rawCons (numeral tag) t
  have low := exact_OpenStatParsedPayloadCountBound B α Γ arg scratch count parsed counted
  have countBound := weakTrans count arg t low (rightSuccessor _ _ (spineField fields arg field))
  have raised := exact_OpenSuccessorCountWeak 8 B α Γ count t countBound
  have span := successorCountBound (B := B) (Γ := Γ) 8 (tag + tag + 1) t margin
  have upper := exact_OpenSparseTagTailOffset tag B α Γ t
  obtain ⟨bound⟩ := weakTrans _ _ node (weakTrans _ _ _ raised span) upper
  obtain ⟨same⟩ := shape
  exact weakTrans _ raw n ⟨orderRight _ (congSuc (symm same)) bound⟩ large

private theorem rawEntries (tag : Nat) (fields : List (OTerm α)) (raw arg scratch n cap : OTerm α)
    (field : arg ∈ fields)
    (shape : D B Γ (eqn raw (rawCons (numeral tag) (packedBody fields))))
    (parsed : D B Γ (unary parsedPayload scratch arg))
    (large : D B Γ (ltF raw (suc n))) (outer : D B Γ (ltF n (suc cap))) :
    D B Γ (entriesBelow scratch cap) := by
  let t := packedBody fields
  let node := rawCons (numeral tag) t
  have rawField : D B Γ (ltF arg node) :=
    strictTrans arg t node (spineField fields arg field) (tailLess (numeral tag) t)
  obtain ⟨small⟩ := rawField
  obtain ⟨same⟩ := shape
  have argBound : D B Γ (ltF arg cap) :=
    strictWeakTrans arg raw cap ⟨orderRight _ (symm same) small⟩ (weakTrans raw n cap large outer)
  apply exact_OpenEntriesBelow B α Γ scratch cap
  intro β j Δ key keep found
  have decoded := renameInto parsed j Δ keep
  rw [unaryRename] at decoded
  have below := renameInto argBound j Δ keep
  rw [orderRename] at below
  have inside := exact_ParserMemberBound B β Δ (arg.relabel j) (scratch.relabel j) key decoded found
  exact rightSuccessor _ _ (strictTrans _ _ _ inside below)

private theorem leftCount (total left right n : OTerm α) (split : D B Γ (eqn total (add left right)))
    (bounded : D B Γ (ltF (successorCount 8 total) (suc n))) :
    D B Γ (ltF (successorCount 8 left) (suc n)) := by
  obtain ⟨equal⟩ := split
  obtain ⟨small⟩ := leftWeakAdd (body := B) (Gamma := Γ) left right
  have apart : D B Γ (ltF left (suc total)) := ⟨orderRight left (congSuc (symm equal)) small⟩
  exact weakTrans _ _ _ (exact_OpenSuccessorCountWeak 8 B α Γ left total apart) bounded

private theorem rightCount (total left right n : OTerm α) (split : D B Γ (eqn total (add left right)))
    (bounded : D B Γ (ltF (successorCount 8 total) (suc n))) :
    D B Γ (ltF (successorCount 8 right) (suc n)) := by
  obtain ⟨equal⟩ := split
  obtain ⟨small⟩ := rightWeakAdd (body := B) (Gamma := Γ) left right
  have apart : D B Γ (ltF right (suc total)) := ⟨orderRight right (congSuc (symm equal)) small⟩
  exact weakTrans _ _ _ (exact_OpenSuccessorCountWeak 8 B α Γ right total apart) bounded

theorem exact_OpenContextStatPartitionFuel : OpenContextStatPartitionFuel := by
  intro B α Γ q payload r f ann label base extras g target part kept removed added
    source destination ks rs ads left right ns nt nk nr na n cap
    shape reads bags kp rp ap sc tc kc rc ac sourceCap targetCap countCap
  let fs := [f,ann,suc label,base,extras]
  let gs := [g,target]
  have sourceGap := rawCountGap 5 fs q base source ns n (by decide) (by simp [fs])
    shape.numbered reads.source sc sourceCap
  have targetGap := rawCountGap 4 gs r target destination nt n (by decide) (by simp [gs])
    shape.ordinary reads.targetList tc targetCap
  have se := rawEntries 5 fs q base source n cap (by simp [fs]) shape.numbered reads.source sourceCap countCap
  have te := rawEntries 4 gs r target destination n cap (by simp [gs]) shape.ordinary reads.targetList targetCap countCap
  have sr := exact_OpenPartitionCountSum B α Γ source left ks rs ns nk nr
    bags.sourcePermutation reads.leftAppend sc kc rc
  have tr := exact_OpenPartitionCountSum B α Γ destination right ks ads nt nk na
    bags.targetPermutation reads.rightAppend tc kc ac
  have k := exact_OpenContextPartEntries B α Γ false source ks rs left cap se reads.leftAppend bags.sourcePermutation
  have d := exact_OpenContextPartEntries B α Γ true source ks rs left cap se reads.leftAppend bags.sourcePermutation
  have a := exact_OpenContextPartEntries B α Γ true destination ks ads right cap te reads.rightAppend bags.targetPermutation
  exact ⟨⟨leftCount ns nk nr n sr sourceGap,k,exact_FunctionalRawRepackOfParser kept ks kp⟩,
    ⟨rightCount ns nk nr n sr sourceGap,d,exact_FunctionalRawRepackOfParser removed rs rp⟩,
    ⟨rightCount nt nk na n tr targetGap,a,exact_FunctionalRawRepackOfParser added ads ap⟩⟩

#print axioms exact_OpenContextStatPartitionFuel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatPartitionFuelProofV1
