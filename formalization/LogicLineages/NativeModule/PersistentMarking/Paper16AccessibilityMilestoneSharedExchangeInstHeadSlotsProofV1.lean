module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadSlotsTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenRowsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

/-! Frozen target SHA-256 `22a8b169f5ffc82fe7dd37655ed2ddd7b129787f19a5bad1f2ed7a56ce6816bb`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadSlotsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (exact_OpenLiteralOtherTag)
open NumberedWindowInternalSparseFieldCellSyntaxProof (moveUnary)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (baseSlots extraSlots)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (numberedHeader)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadSlotsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem fieldAtAddress (p : Program 1) (x raw node out : OTerm α)
    (read : D B Γ (unary rawLeast raw x)) (same : D B Γ (eqn raw node))
    (found : D B Γ (unary p out node)) : D B Γ (unary (applyUnary p rawLeast) out x) :=
  makeUnary p rawLeast out x raw (moveUnary p out node raw (same.map symm) found) read

theorem exact_OpenConstructorSlotValues : OpenConstructorSlotValues := by
  intro B α Γ x raw read
  constructor
  · intro f b same
    let node := rawCons (numeral 4) (packedBody [f,b])
    have literalTag : D B Γ (unary (literal 1 4) (numeral 4) node) := literalGraph 4 ![node]
    have fields := packedNode (literal 1 4) (numeral 4) [f,b] literalTag
    have rawHeader : D B Γ (unary (header 4 2) (suc z) raw) :=
      moveUnary (header 4 2) (suc z) node raw (same.map symm) fields.1
    have no := fieldAtAddress (header 5 5) x raw node z read same
      (exact_OpenLiteralOtherTag 5 4 5 [f,b] (by decide))
    have base : D B Γ (unary baseSlots b x) :=
      zeroBranchIntro numberedHeader (applyUnary (field 1) rawLeast) (applyUnary (field 3) rawLeast)
        b ![x] no (fieldAtAddress (field 1) x raw node b read same fields.2.2.1)
    have extra : D B Γ (unary extraSlots z x) :=
      zeroBranchIntro numberedHeader (constantZero 1) (applyUnary (field 4) rawLeast)
        z ![x] no (constantZeroValue ![x])
    exact ⟨rawHeader,base,extra⟩
  · intro f t k b e same
    let node := rawCons (numeral 5) (packedBody [f,t,k,b,e])
    have literalTag : D B Γ (unary (literal 1 5) (numeral 5) node) := literalGraph 5 ![node]
    have fields := packedNode (literal 1 5) (numeral 5) [f,t,k,b,e] literalTag
    have rawHeader : D B Γ (unary (header 5 5) (suc z) raw) :=
      moveUnary (header 5 5) (suc z) node raw (same.map symm) fields.1
    have yes := fieldAtAddress (header 5 5) x raw node (suc z) read same fields.1
    have base : D B Γ (unary baseSlots b x) :=
      successorBranchIntro numberedHeader (applyUnary (field 1) rawLeast) (applyUnary (field 3) rawLeast)
        b z ![x] yes (fieldAtAddress (field 3) x raw node b read same fields.2.2.2.2.1)
    have extra : D B Γ (unary extraSlots e x) :=
      successorBranchIntro numberedHeader (constantZero 1) (applyUnary (field 4) rawLeast)
        e z ![x] yes (fieldAtAddress (field 4) x raw node e read same fields.2.2.2.2.2.1)
    exact ⟨rawHeader,base,extra⟩

#print axioms exact_OpenConstructorSlotValues

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadSlotsProofV1
