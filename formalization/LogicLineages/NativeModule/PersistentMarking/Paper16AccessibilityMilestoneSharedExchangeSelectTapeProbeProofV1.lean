module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanSupportProof

/-! Frozen target SHA-256 `80f972af1f6dd6a5f0130e615741a0d72ea720342417ec6634427458a029d7df`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero branch)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionAccept)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanSupportProof (acceptOfLess)
open ID1Completion.InternalRawListRecursion (lookup drop)
open ID1Completion.InternalRawListRecursionSyntaxProof (lookupGraph dropGraph)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbesTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (rawSelectParsed rawSelectFlag rawSelectDrop)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)
open Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1 (physicalCopyLabel)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem slotReport (n : Nat) (side : Fin 3) (value packed : OTerm α) (xs : Fin 3 → OTerm α)
    (shape : D B Γ (eqn (xs side) packed))
    (given : D B Γ (unary (field n) value packed)) :
    D B Γ (programGraph (frameSlot n side) value xs) :=
  onTape (field n) side value xs (exchangeImageUnaryTape (field n) packed (xs side) value (shape.map symm) given)

private theorem payloadFlag (q payload r flag index domains : OTerm α)
    (shape : D B Γ (eqn payload (rawCons (numeral 2) (packedBody [flag,index,domains])))) :
    D B Γ (programGraph (frameSlot 0 1) flag ![q,payload,r]) := by
  let p := rawCons (numeral 2) (packedBody [flag,index,domains])
  have fields := (packedNode (body := B) (Γ := Γ) (literal 1 2) (numeral 2)
    [flag,index,domains] (literalGraph 2 ![p])).2
  exact slotReport 0 1 flag p ![q,payload,r] shape fields.1

private theorem onSelectedTape (P : Program 1) (q w r f ann label bs es flag index domains out : OTerm α)
    (extra : Bool)
    (shape : SelectTapeShape B Γ q w f ann label bs es flag index domains extra)
    (data : D B Γ (unary P out (if extra then es else bs))) :
    D B Γ (programGraph
      (branch (frameSlot 0 1) (.composition P ![frameSlot 3 0]) (.composition P ![frameSlot 4 0]))
      out ![q,w,r]) := by
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let slot := if extra then 4 else 3
  let raw := if extra then es else bs
  let node := labelOutput f ann (suc label) bs es
  have fields := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5)
    [f,ann,suc label,bs,es] (literalGraph 5 ![node])).2
  have read : D B Γ (programGraph (frameSlot slot 0) raw xs) := by
    apply slotReport slot 0 raw node xs shape.numbered
    cases extra
    · exact fields.2.2.2.1
    · exact fields.2.2.2.2.1
  have typed : D B Γ (programGraph (.composition P ![frameSlot slot 0]) out xs) := by
    apply compositionValue P ![frameSlot slot 0] out xs ![raw] data
    intro i
    obtain rfl := Fin.eq_zero i
    exact read
  have guard := payloadFlag q w r flag index domains shape.payloadFields
  cases extra
  · have flagZero : D B Γ (eqn flag z) := shape.flagValue
    have zero := outputTransport (frameSlot 0 1) flag z xs flagZero guard
    exact zeroBranchIntro (frameSlot 0 1) (.composition P ![frameSlot 3 0])
      (.composition P ![frameSlot 4 0]) out xs zero typed
  · obtain ⟨n,positive⟩ : ∃ n : OTerm α, D B Γ (eqn flag (suc n)) := shape.flagValue
    have nz := outputTransport (frameSlot 0 1) flag (suc n) xs positive guard
    exact successorBranchIntro (frameSlot 0 1) (.composition P ![frameSlot 3 0])
      (.composition P ![frameSlot 4 0]) out n xs nz typed

theorem exact_OpenSelectTapeDecoder : OpenSelectTapeDecoder := by
  intro B α Γ q w r f ann label bs es flag index domains code out extra shape decoded parsed
  exact andI (onSelectedTape parsedPayload q w r f ann label bs es flag index domains code extra shape decoded)
    (onSelectedTape parser q w r f ann label bs es flag index domains out extra shape parsed)

theorem exact_OpenSelectTapeLookupDrop : OpenSelectTapeLookupDrop := by
  intro B α Γ q w r f ann label bs es flag index domains code picked suffix extra shape decoded looked dropped member
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let p := rawCons (numeral 2) (packedBody [flag,index,domains])
  let node := labelOutput f ann (suc label) bs es
  have fields := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5)
    [f,ann,suc label,bs,es] (literalGraph 5 ![node]))
  have payload := (packedNode (body := B) (Γ := Γ) (literal 1 2) (numeral 2)
    [flag,index,domains] (literalGraph 2 ![p])).2
  have atIndex := slotReport 1 1 index p xs shape.payloadFields payload.2.1
  have stamp := slotReport 2 0 (suc label) node xs shape.numbered fields.2.2.2.1
  have liftAt (P : Program 2) (out : OTerm α)
      (run : D B Γ (programGraph P out ![index,code])) :
      D B Γ (programGraph (.composition P ![frameSlot 1 1,rawSelectDecoded]) out xs) :=
    compositionValue P ![frameSlot 1 1,rawSelectDecoded] out xs ![index,code] run
      (fun i => Fin.cases atIndex (Fin.cases decoded (fun n => Fin.elim0 n)) i)
  have seed : D B Γ (programGraph rawSelectSeed picked xs) := liftAt lookup picked looked
  have droppedOnTape : D B Γ (programGraph rawSelectDrop suffix xs) := liftAt drop suffix dropped
  have belongs : D B Γ (bit rawSelectMember xs) :=
    compositionValue scratchMember ![rawSelectDecoded,rawSelectSeed] (suc z) xs ![code,picked] member
      (fun i => Fin.cases decoded (Fin.cases seed (fun n => Fin.elim0 n)) i)
  have headerAt : D B Γ (unary (header 5 5) (suc z) q) :=
    exchangeImageUnaryTape (header 5 5) node q (suc z) (shape.numbered.map symm) fields.1
  have stampAt : D B Γ (bit physicalCopyLabel xs) :=
    compositionValue ltTest ![constantZero 3,frameSlot 2 0] (suc z) xs ![z,suc label]
      (acceptOfLess z (suc label) (zeroBelowSuccessor label))
      (fun i => Fin.cases (constantZeroValue xs) (Fin.cases stamp (fun n => Fin.elim0 n)) i)
  have accepted : D B Γ (bit rawSelectLookupCheck xs) :=
    conjunctionAccept (onRaw (header 5 5) 0) (conjunction physicalCopyLabel rawSelectMember) xs
      (onTape _ 0 (suc z) xs headerAt)
      (conjunctionAccept physicalCopyLabel rawSelectMember xs stampAt belongs)
  exact andI seed (andI droppedOnTape accepted)

theorem exact_RetapeSelectFlag : RetapeSelectFlag := by
  intro B α Γ q r q' r' payload flag index domains shape checked
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  let ys : Fin 3 → OTerm α := ![q',payload,r']
  let mid : Fin 2 → OTerm α := ![flag,numeral 2]
  have accepted : D B Γ (programGraph ltTest (suc z) mid) := by
    apply compositionRecover ltTest ![frameSlot 0 1,literal 3 2] (suc z) xs mid checked
    intro i
    exact Fin.cases (payloadFlag q payload r flag index domains shape)
      (Fin.cases (literalGraph 2 xs) (fun n => Fin.elim0 n)) i
  apply compositionValue ltTest ![frameSlot 0 1,literal 3 2] (suc z) ys mid accepted
  intro i
  exact Fin.cases (payloadFlag q' payload r' flag index domains shape)
    (Fin.cases (literalGraph 2 ys) (fun n => Fin.elim0 n)) i

#print axioms exact_OpenSelectTapeDecoder
#print axioms exact_OpenSelectTapeLookupDrop
#print axioms exact_RetapeSelectFlag

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbeProofV1
