module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesRawSlotBoundTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFrameZeroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserThinOpenConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesRawSlotBoundProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open SourceComputabilityFormulaSupportProof (numeral)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue valueUnique headTransport)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestProof (rejectForwardOrder)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalRawListRecursionProof (nilRecover)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalSquareRootArithmeticSupportProof (strictTrans orderRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralAtomicFrameZeroProof (nodeTagReject)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparseFieldCellSyntaxProof (moveUnary)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserThinOpenConsProof (exact_OriginalSparseParserNil)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody Reports makeUnary takeUnary)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell packedReports)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparseScratchMembership
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (numberedHeader)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (baseSlots extraSlots)
open Paper16AccessibilityMilestoneConstructorCoordinatesParserBoundProofV2 (exact_ParserMemberBound)
open Paper16AccessibilityMilestoneConstructorCoordinatesRawSlotBoundTargetsV1
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem rawOnAddress (p : Program 1) (out x raw shape : OTerm α)
    (read : Nonempty (Derivation B Γ (unary rawLeast raw x)))
    (packed : Nonempty (Derivation B Γ (eqn raw shape)))
    (sub : Nonempty (Derivation B Γ (unary p out shape))) :
    Nonempty (Derivation B Γ (unary (applyUnary p rawLeast) out x)) :=
  makeUnary p rawLeast out x raw (moveUnary p out shape raw (by
    obtain ⟨eq⟩ := packed
    exact ⟨symm eq⟩) sub) read

private theorem reports (tag : Nat) (fields : List (OTerm α)) :
    Reports B Γ (rawCons (numeral tag) (packedBody fields)) cellTail fields := by
  obtain ⟨c⟩ := canonicalCell (body := B) (Γ := Γ) (numeral tag) (packedBody fields)
  exact packedReports _ cellTail fields
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight c)⟩

private theorem ordinaryReject (f b : OTerm α) :
    Nonempty (Derivation B Γ (unary (header 5 5) z (rawCons (numeral 4) (packedBody [f,b])))) := by
  have h : Nonempty (Derivation B Γ (ltF (numeral 4 : OTerm α) (numeral 5))) :=
    successorOrder (numeral 3) (numeral 4)
      (successorOrder (numeral 2) (numeral 3)
        (successorOrder (numeral 1) (numeral 2)
          (successorOrder (numeral 0) (numeral 1) (zeroBelowSuccessor z))))
  exact nodeTagReject 5 5 (numeral 4) [f,b] (rejectForwardOrder (numeral 4) (numeral 5) h)

private theorem memberFromField (extras : Bool) (x raw decoded seed slot : OTerm α)
    (tag : Nat) (fields : List (OTerm α)) (inFields : slot ∈ fields)
    (packing : Nonempty (Derivation B Γ (eqn raw (rawCons (numeral tag) (packedBody fields)))))
    (found : slotReport (B := B) (Γ := Γ) extras x decoded)
    (member : Nonempty (Derivation B Γ (memberGraph decoded seed)))
    (fieldRun : Nonempty (Derivation B Γ (unary (if extras then extraSlots else baseSlots) slot x))) :
    Nonempty (Derivation B Γ (ltF seed raw)) := by
  have parsed := takeUnary parsedPayload (if extras then extraSlots else baseSlots) decoded x slot found fieldRun
  have child := exact_ParserMemberBound B α Γ slot decoded seed parsed member
  have selected := exact_PackedRawFieldBound B α Γ (numeral tag) fields slot inFields
  obtain ⟨lt⟩ := strictTrans seed slot (rawCons (numeral tag) (packedBody fields)) child selected
  obtain ⟨eq⟩ := packing
  exact ⟨orderRight seed (symm eq) lt⟩

private theorem impossibleExtra (x raw decoded seed f b : OTerm α)
    (read : Nonempty (Derivation B Γ (unary rawLeast raw x)))
    (packed : Nonempty (Derivation B Γ (eqn raw (rawCons (numeral 4) (packedBody [f,b])))))
    (found : slotReport (B := B) (Γ := Γ) true x decoded)
    (member : Nonempty (Derivation B Γ (memberGraph decoded seed))) :
    Nonempty (Derivation B Γ (ltF seed raw)) := by
  have rejected : Nonempty (Derivation B Γ (unary numberedHeader z x)) :=
    rawOnAddress (header 5 5) z x raw _ read packed (ordinaryReject f b)
  have actual : Nonempty (Derivation B Γ (unary extraSlots z x)) :=
    zeroBranchIntro numberedHeader (constantZero 1) (applyUnary (field 4) rawLeast)
      z ![x] rejected (constantZeroValue ![x])
  have observed := takeUnary parsedPayload extraSlots decoded x z found actual
  have empty : Nonempty (Derivation B Γ (unary parsedPayload z z)) := by
    apply compositionValue predecessor (Fin.cons parser Fin.elim0) z ![z] ![suc z]
      (predecessorSuccessor z)
    intro i
    obtain rfl := Fin.eq_zero i
    exact exact_OriginalSparseParserNil
  have eq := valueUnique parsedPayload decoded z ![z] observed empty
  have falseMember : Nonempty (Derivation B Γ (memberGraph z seed)) :=
    headTransport scratchMember (suc z) decoded z ![seed] eq member
  have bad := nilRecover memberBase memberStep (suc z) ![seed] falseMember
  obtain ⟨zero⟩ := valueUnique memberBase (suc z) z ![seed] bad (constantZeroValue ![seed])
  exact ⟨Derivation.explosion (sucNeZeroApply zero)⟩

theorem exact_RawConstructorSlotBound : RawConstructorSlotBound := by
  intro B α Γ extras x raw decoded seed read found member
  constructor
  · intro f b packed
    cases extras
    · have picked : Nonempty (Derivation B Γ (unary (field 1) b
          (rawCons (numeral 4) (packedBody [f,b])))) := (reports (B := B) (Γ := Γ) 4 [f,b]).2.1
      have no : Nonempty (Derivation B Γ (unary numberedHeader z x)) :=
        rawOnAddress (header 5 5) z x raw _ read packed (ordinaryReject f b)
      have actual : Nonempty (Derivation B Γ (unary baseSlots b x)) :=
        zeroBranchIntro numberedHeader (applyUnary (field 1) rawLeast) (applyUnary (field 3) rawLeast)
          b ![x] no (rawOnAddress (field 1) b x raw _ read packed picked)
      exact memberFromField false x raw decoded seed b 4 [f,b] (by simp) packed found member actual
    · exact impossibleExtra x raw decoded seed f b read packed found member
  · intro f t k b e packed
    let fields := [f,t,k,b,e]
    let shape := rawCons (numeral 5) (packedBody fields)
    have tag : Nonempty (Derivation B Γ (unary (literal 1 5) (numeral 5) shape)) := literalGraph 5 ![shape]
    have yes : Nonempty (Derivation B Γ (unary numberedHeader (suc z) x)) :=
      rawOnAddress (header 5 5) (suc z) x raw shape read packed
        (packedNode (literal 1 5) (numeral 5) fields tag).1
    have slots := reports (B := B) (Γ := Γ) 5 fields
    cases extras
    · have base : Nonempty (Derivation B Γ (unary (field 3) b shape)) := slots.2.2.2.1
      have actual : Nonempty (Derivation B Γ (unary baseSlots b x)) :=
        successorBranchIntro numberedHeader (applyUnary (field 1) rawLeast) (applyUnary (field 3) rawLeast)
          b z ![x] yes (rawOnAddress (field 3) b x raw shape read packed base)
      exact memberFromField false x raw decoded seed b 5 fields (by simp [fields]) packed found member actual
    · have extra : Nonempty (Derivation B Γ (unary (field 4) e shape)) := slots.2.2.2.2.1
      have actual : Nonempty (Derivation B Γ (unary extraSlots e x)) :=
        successorBranchIntro numberedHeader (constantZero 1) (applyUnary (field 4) rawLeast)
          e z ![x] yes (rawOnAddress (field 4) e x raw shape read packed extra)
      exact memberFromField true x raw decoded seed e 5 fields (by simp [fields]) packed found member actual

#print axioms exact_RawConstructorSlotBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesRawSlotBoundProofV2
