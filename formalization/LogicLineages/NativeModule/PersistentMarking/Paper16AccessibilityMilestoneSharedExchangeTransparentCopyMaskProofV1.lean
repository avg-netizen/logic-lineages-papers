module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyMaskTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyOwnersProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyRankProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof

/-! Frozen target SHA-256 `9aec70d4dca486f03a73070c0de35fce72ce376c245f0ad8f9a02e4e77f1f600`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyMaskProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardIntroProofV1 (exact_OpenCopyGuardIntro)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1 (allCopyRelations)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardOpenProofV1 (exact_OpenGuardedTransparentCopyLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardTargetsV1 (guardedTransparentCopyLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyMaskTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyOwnersProofV1 (exact_OpenCopyEmitterOwners copyOwnerListRename)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyRankProofV1 (exact_OpenCopyEmitterRankMask)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1 (copyPayload copyOwnerListTerm)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1
  (physicalCopyCheck physicalCopyLabel physicalCopyBag physicalOwnerCheck)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1 (physicalCopyRankMask)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {α : Type}

private theorem labelRename {β : Type} (f t k bs es : OTerm α) (j : α → β) :
    (labelOutput f t k bs es).relabel j =
      labelOutput (f.relabel j) (t.relabel j) (k.relabel j) (bs.relabel j) (es.relabel j) :=
  numberedRename f t k bs es j

private theorem markRename {β : Type} (f args : OTerm α) (j : α → β) :
    (markInput f args).relabel j = markInput (f.relabel j) (args.relabel j) :=
  ordinaryRename f args j

private theorem copyPayloadRename {β : Type} (j : α → β) :
    (copyPayload : OTerm α).relabel j = (copyPayload : OTerm β) := by
  simp only [copyPayload,NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof.rawConsRename,
    ID1Completion.GuardedSourceSyntaxProof.numeralRename,zRelabel]

theorem exact_OpenCopyEmitterPhysicalMask : OpenCopyEmitterPhysicalMask := by
  intro B α Γ f t k bs es targetHead domains q r
  let goal := bit physicalCopyCheck ![q,copyPayload,r]
  apply exact_OpenCopyEmitterOwners B α Γ f t k bs es domains goal
  intro β j Δ decoded _ parse owners
  let before := f.relabel j
  let after := targetHead.relabel j
  let ty := t.relabel j
  let stamp := k.relabel j
  let base := bs.relabel j
  let extra := es.relabel j
  let args := copyOwnerListTerm before stamp base extra domains
  let source := labelOutput before ty (suc stamp) base extra
  let target := markInput after args
  let tape : Fin 3 → OTerm β := ![source,copyPayload,target]
  have sourceNode := packedNode (body := B) (Γ := Δ) (literal 1 5) (numeral 5)
    [before,ty,suc stamp,base,extra] (literalGraph 5 ![source])
  have targetNode := packedNode (body := B) (Γ := Δ) (literal 1 4) (numeral 4)
    [after,args] (literalGraph 4 ![target])
  have parsedAt : D B Δ (programGraph (.composition parsedPayload ![frameSlot 1 2]) decoded tape) := by
    apply compositionValue parsedPayload ![frameSlot 1 2] decoded tape ![args]
      (by simpa only [unary,args,before,stamp,base,extra,copyOwnerListRename] using parse)
    intro i
    obtain rfl := Fin.eq_zero i
    exact onTape (field 1) 2 args tape targetNode.2.2.1
  have chosen := exact_OpenCopyGuardIntro physicalOwnerCheck B β Δ decoded source
    (by simpa only [q,source,before,ty,stamp,base,extra,labelRename,sucRelabel] using owners)
  have bag : D B Δ (bit physicalCopyBag tape) := by
    apply compositionValue (allCopyRelations physicalOwnerCheck)
      ![.composition parsedPayload ![frameSlot 1 2],.projection 0] (suc z) tape ![decoded,source] chosen
    intro i
    exact Fin.cases parsedAt (Fin.cases (projectionValue 0 tape) (fun l => Fin.elim0 l)) i
  have label : D B Δ (bit physicalCopyLabel tape) := by
    apply compositionValue ltTest ![constantZero 3,frameSlot 2 0] (suc z) tape ![z,suc stamp]
      (acceptOfLess z (suc stamp) (zeroBelowSuccessor stamp))
    intro i
    exact Fin.cases (constantZeroValue tape)
      (Fin.cases (onTape (field 2) 0 (suc stamp) tape sourceNode.2.2.2.1) (fun h => Fin.elim0 h)) i
  have result : D B Δ (bit physicalCopyCheck tape) :=
    conjunctionAccept _ _ tape (onTape (header 5 5) 0 (suc z) tape sourceNode.1)
      (conjunctionAccept _ _ tape (onTape (header 4 2) 2 (suc z) tape targetNode.1)
        (conjunctionAccept _ _ tape label bag))
  simp only [goal,bit,programRename,tripleInputsRename,sucRelabel,zRelabel,q,r,labelRename,markRename,
    copyPayloadRename,copyOwnerListRename]
  exact result

theorem exact_OpenMaskedTransparentCopyLeaf : OpenMaskedTransparentCopyLeaf := by
  intro S K V old f g B α Γ k bs es q r pair sourceMember left right
  let tape : Fin 3 → OTerm α := ![q,copyPayload,r]
  let inner := guardedTransparentCopyLeaf S K V old
  have base := exact_OpenGuardedTransparentCopyLeaf S K V old f g B α Γ k bs es pair sourceMember left right
  have owner := exact_OpenCopyEmitterPhysicalMask B α Γ (numeral f) (numeral (declaration g).1) k bs es
    (numeral g) (declaration g).2
  have rank := exact_OpenCopyEmitterRankMask S K f g B α Γ (numeral (declaration g).1) k bs es pair sourceMember
  change D B Γ (bit (conjunction (inner 3) (conjunction physicalCopyCheck (physicalCopyRankMask S K))) tape)
  exact conjunctionAccept _ _ tape base (conjunctionAccept _ _ tape owner rank)

#print axioms exact_OpenCopyEmitterPhysicalMask
#print axioms exact_OpenMaskedTransparentCopyLeaf

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyMaskProofV1
