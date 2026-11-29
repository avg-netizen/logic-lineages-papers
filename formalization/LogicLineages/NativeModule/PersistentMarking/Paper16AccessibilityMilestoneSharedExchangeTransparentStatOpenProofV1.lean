module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatCheckedTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

/-! Frozen target SHA-256 402c60b08e01c5757eac16c7856cb27048aa2aeb63d93bcf2eca0f3b10558e63. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept constantZeroValue)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalAtomicApplicationShapeObjectEmitterProof (addressGraph)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRank)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatTargetsV2
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatCheckedTargetsV1
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1 (physicalCopyLabel)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1
  (copyRankSourceMember copyRankAddress copyEndpointRank)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkPair rawStatMarkCheck)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1 (statRankAgreement)
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1 (allStatRemoved)
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem liftUnary (P : Program 1) (F : Program 3) (xs : Fin 3 → OTerm α)
    (a b : OTerm α) (p : D B Γ (unary P b a)) (f : D B Γ (programGraph F a xs)) :
    D B Γ (programGraph (.composition P ![F]) b xs) := by
  apply compositionValue P ![F] b xs ![a] p
  intro i
  obtain rfl := Fin.eq_zero i
  exact f

private theorem liftBinary (P : Program 2) (F G : Program 3) (xs : Fin 3 → OTerm α)
    (a b c : OTerm α) (r : D B Γ (programGraph P c ![a,b]))
    (f : D B Γ (programGraph F a xs)) (g : D B Γ (programGraph G b xs)) :
    D B Γ (programGraph (.composition P ![F,G]) c xs) := by
  apply compositionValue P ![F,G] c xs ![a,b] r
  exact fun i => Fin.cases f (Fin.cases g (fun j => Fin.elim0 j)) i

private theorem rankOnTape (S : Spine.Signature) (K : List Ty) (side : Fin 3)
    (xs : Fin 3 → OTerm α) (rank : OTerm α)
    (held : D B Γ (unary (headRank S K) rank (addressTerm z z (xs side)))) :
    D B Γ (programGraph (copyEndpointRank S K side) rank xs) := by
  have address : D B Γ (programGraph (copyRankAddress side) (addressTerm z z (xs side)) xs) := by
    apply compositionValue addressEmitter ![constantZero 3,constantZero 3,.projection side]
      (addressTerm z z (xs side)) xs ![z,z,xs side] (addressGraph z z (xs side))
    exact fun i => Fin.cases (constantZeroValue xs) (Fin.cases (constantZeroValue xs)
      (Fin.cases (projectionValue side xs) (fun j => Fin.elim0 j))) i
  exact liftUnary (headRank S K) (copyRankAddress side) xs _ rank held address

private theorem parserOnTape (i : Fin 3) (xs : Fin 3 → OTerm α) (raw code : OTerm α)
    (fieldRead : D B Γ (programGraph (statPartitionField i) raw xs))
    (parsed : D B Γ (unary parser (suc code) raw)) :
    D B Γ (programGraph (statReplayParser i) (suc z) xs) := by
  exact successorBranchIntro (.composition parser ![statPartitionField i])
    (constantZero 3) (literal 3 1) (suc z) code xs
    (liftUnary parser (statPartitionField i) xs raw (suc code) parsed fieldRead) (literalGraph 1 xs)

set_option maxHeartbeats 850000 in
theorem exact_OpenTransparentStatChecked : OpenTransparentStatChecked := by
  intro S K V Decl B α Γ q payload r f ann label base extras g target part kept removed added
    src dst ks rs ads left right sourceRank targetRank shape qV rV sourceMember targetMember declaration
    oldRank newRank sameRank parsesKept parsesRemoved parsesAdded reads bags scanned
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  let qPack := labelOutput f ann (suc label) base extras
  let rPack := markInput g target
  let wPack := rawCons (numeral 4) (packedBody [part])
  let partPack := rawCons (numeral 0) (packedBody [kept,removed,added])
  have qNode := packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5)
    [f,ann,suc label,base,extras] (literalGraph 5 ![qPack])
  have rNode := packedNode (body := B) (Γ := Γ) (literal 1 4) (numeral 4)
    [g,target] (literalGraph 4 ![rPack])
  have wNode := packedNode (body := B) (Γ := Γ) (literal 1 4) (numeral 4)
    [part] (literalGraph 4 ![wPack])
  have partNode := packedNode (body := B) (Γ := Γ) (literal 1 0) (numeral 0)
    [kept,removed,added] (literalGraph 0 ![partPack])
  have onQ (P : Program 1) (a : OTerm α) (held : D B Γ (unary P a qPack)) :
      D B Γ (unary P a q) :=
    exchangeImageUnaryTape P qPack q a (shape.numbered.map symm) held
  have onR (P : Program 1) (a : OTerm α) (held : D B Γ (unary P a rPack)) :
      D B Γ (unary P a r) :=
    exchangeImageUnaryTape P rPack r a (shape.ordinary.map symm) held
  have onW (P : Program 1) (a : OTerm α) (held : D B Γ (unary P a wPack)) :
      D B Γ (unary P a payload) :=
    exchangeImageUnaryTape P wPack payload a (shape.wrapper.map symm) held
  have partitionRead : D B Γ (programGraph (frameSlot 0 1) part xs) :=
    onTape (field 0) 1 part xs (onW (field 0) part wNode.2.1)
  have partField (i : Fin 3) (raw : OTerm α)
      (value : D B Γ (unary (field i.val) raw partPack)) :
      D B Γ (programGraph (statPartitionField i) raw xs) :=
    liftUnary (field i.val) (frameSlot 0 1) xs part raw
      (exchangeImageUnaryTape (field i.val) partPack part raw (shape.fields.map symm) value) partitionRead
  have keptField := partField 0 kept partNode.2.1
  have removedField := partField 1 removed partNode.2.2.1
  have addedField := partField 2 added partNode.2.2.2.1
  have payloadGuard : D B Γ (programGraph (guard 4 1) (suc z) xs) :=
    liftUnary (header 4 1) (.projection 1) xs payload (suc z)
      (onW (header 4 1) (suc z) wNode.1) (projectionValue 1 xs)
  have physicalHeader : D B Γ (programGraph statPartitionHeader (suc z) xs) :=
    liftUnary (header 0 3) (frameSlot 0 1) xs part (suc z)
      (exchangeImageUnaryTape (header 0 3) partPack part (suc z) (shape.fields.map symm) partNode.1)
      partitionRead
  have positiveLabel : D B Γ (programGraph physicalCopyLabel (suc z) xs) :=
    liftBinary ltTest (constantZero 3) (frameSlot 2 0) xs z (suc label) (suc z)
      (acceptOfLess z (suc label) (zeroBelowSuccessor label)) (constantZeroValue xs)
      (onTape (field 2) 0 (suc label) xs (onQ (field 2) (suc label) qNode.2.2.2.1))
  have physicalShape : D B Γ (programGraph rawStatShapeCheck (suc z) xs) :=
    conjunctionAccept _ _ xs (onTape (header 5 5) 0 (suc z) xs (onQ (header 5 5) (suc z) qNode.1))
      (conjunctionAccept _ _ xs (onTape (header 4 2) 2 (suc z) xs (onR (header 4 2) (suc z) rNode.1))
        (conjunctionAccept _ _ xs positiveLabel physicalHeader))
  have fRead := onTape (field 0) 0 f xs (onQ (field 0) f qNode.2.1)
  have gRead := onTape (field 0) 2 g xs (onR (field 0) g rNode.2.1)
  have fListed : D B Γ (programGraph (copyRankSourceMember S K) (suc z) xs) :=
    liftUnary (literalMember (fixed S K).window.2) (frameSlot 0 0) xs f (suc z) sourceMember fRead
  have gListed : D B Γ (programGraph (statReplayTargetMember S K) (suc z) xs) :=
    liftUnary (literalMember (fixed S K).window.2) (frameSlot 0 2) xs g (suc z) targetMember gRead
  have result : D B Γ (programGraph (statReplayResult Decl) (suc z) xs) :=
    liftBinary equalityTest (frameSlot 1 0) (.composition Decl ![frameSlot 0 2]) xs ann ann (suc z)
      (equalitySelf ann) (onTape (field 1) 0 ann xs (onQ (field 1) ann qNode.2.2.1))
      (liftUnary Decl (frameSlot 0 2) xs g ann declaration gRead)
  have rank : D B Γ (programGraph (statRankAgreement S K) (suc z) xs) :=
    liftBinary equalityTest (copyEndpointRank S K 2) (copyEndpointRank S K 0) xs targetRank sourceRank
      (suc z) sameRank (rankOnTape S K 2 xs targetRank newRank) (rankOnTape S K 0 xs sourceRank oldRank)
  have sourceList : D B Γ (programGraph statSourceList src xs) :=
    liftUnary parsedPayload (frameSlot 3 0) xs base src reads.source
      (onTape (field 3) 0 base xs (onQ (field 3) base qNode.2.2.2.2.1))
  have targetList : D B Γ (programGraph statTargetList dst xs) :=
    liftUnary parsedPayload (frameSlot 1 2) xs target dst reads.targetList
      (onTape (field 1) 2 target xs (onR (field 1) target rNode.2.2.1))
  have keptList : D B Γ (programGraph (statPartitionList 0) ks xs) :=
    liftUnary parsedPayload (statPartitionField 0) xs kept ks reads.keptList keptField
  have removedList : D B Γ (programGraph (statPartitionList 1) rs xs) :=
    liftUnary parsedPayload (statPartitionField 1) xs removed rs reads.removedList removedField
  have addedList : D B Γ (programGraph (statPartitionList 2) ads xs) :=
    liftUnary parsedPayload (statPartitionField 2) xs added ads reads.addedList addedField
  have sourceAppend : D B Γ (programGraph (statPartitionAppend 1) left xs) :=
    liftBinary append (statPartitionList 0) (statPartitionList 1) xs ks rs left
      reads.leftAppend keptList removedList
  have targetAppend : D B Γ (programGraph (statPartitionAppend 2) right xs) :=
    liftBinary append (statPartitionList 0) (statPartitionList 2) xs ks ads right
      reads.rightAppend keptList addedList
  have sourcePerm : D B Γ (programGraph statSourcePermutation (suc z) xs) :=
    liftBinary permutation statSourceList (statPartitionAppend 1) xs src left (suc z)
      bags.sourcePermutation sourceList sourceAppend
  have targetPerm : D B Γ (programGraph statTargetPermutation (suc z) xs) :=
    liftBinary permutation statTargetList (statPartitionAppend 2) xs dst right (suc z)
      bags.targetPermutation targetList targetAppend
  have nonempty : D B Γ (programGraph statRemovedNonempty (suc z) xs) :=
    liftBinary ltTest (constantZero 3) (statPartitionList 1) xs z rs (suc z)
      (acceptOfLess z rs bags.nonemptyRemoval) (constantZeroValue xs) removedList
  have bagCheck : D B Γ (programGraph rawStatBagsCheck (suc z) xs) :=
    conjunctionAccept _ _ xs sourcePerm (conjunctionAccept _ _ xs targetPerm nonempty)
  have markCheck : D B Γ (programGraph (rawStatMarkCheck Decl) (suc z) xs) :=
    liftBinary (allStatRemoved (statMarkPair Decl)) (statPartitionList 2) (statPartitionList 1)
      xs ads rs (suc z) scanned addedList removedList
  have checked : D B Γ (programGraph (transparentStatCheck S K V Decl) (suc z) xs) :=
    conjunctionAccept _ _ xs payloadGuard
      (conjunctionAccept _ _ xs (onTape V 0 (suc z) xs qV)
        (conjunctionAccept _ _ xs (onTape V 2 (suc z) xs rV)
          (conjunctionAccept _ _ xs physicalShape
            (conjunctionAccept _ _ xs fListed
              (conjunctionAccept _ _ xs gListed
                (conjunctionAccept _ _ xs result
                  (conjunctionAccept _ _ xs rank
                    (conjunctionAccept _ _ xs (parserOnTape 0 xs kept ks keptField parsesKept)
                      (conjunctionAccept _ _ xs (parserOnTape 1 xs removed rs removedField parsesRemoved)
                        (conjunctionAccept _ _ xs (parserOnTape 2 xs added ads addedField parsesAdded)
                          (conjunctionAccept _ _ xs bagCheck markCheck)))))))))))
  exact ⟨checked,physicalShape,bagCheck,markCheck,fListed,rank⟩

theorem exact_OpenTransparentStatLeaf : OpenTransparentStatLeaf := by
  intro S K V Decl old B α Γ q payload r f ann label base extras g target part kept removed added
    src dst ks rs ads left right sourceRank targetRank shape qV rV sourceMember targetMember declaration
    oldRank newRank sameRank parsesKept parsesRemoved parsesAdded reads bags scanned
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  have paid := exact_OpenTransparentStatChecked S K V Decl B α Γ q payload r f ann label base extras
    g target part kept removed added src dst ks rs ads left right sourceRank targetRank
    shape qV rV sourceMember targetMember declaration oldRank newRank sameRank parsesKept parsesRemoved
    parsesAdded reads bags scanned
  change D B Γ (bit (branch (transparentStatCheck S K V Decl) (old 4) (literal 3 1)) xs)
  exact successorBranchIntro (transparentStatCheck S K V Decl) (old 4) (literal 3 1)
    (suc z) z xs paid.checked (literalGraph 1 xs)

#print axioms exact_OpenTransparentStatChecked
#print axioms exact_OpenTransparentStatLeaf

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatOpenProofV1
