module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextLabelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLabelObserverProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectSelectorsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextLabelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalControlGraphSupportProof (successorValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalAtomicRefinementObjectSelectorsProof (literalAddress)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldCellSyntaxProof (moveUnary)
open NumberedWindowInternalSparsePathEnvelope (applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (numberedHeader finiteLabelValue)
open Paper16AccessibilityMilestoneWrappedJoinedContextCompareProofV1 (exact_OpenContextLabelSame)
open Paper16AccessibilityMilestoneWrappedJoinedContextLabelTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedLabelObserverProofV1 (exact_NumberedLabelAtFilteredLeast)
open Paper16AccessibilityMilestoneWrappedJoinedLabelObserverTargetsV1 (numberedLabelStamp)
open Paper16AccessibilityMilestoneWrappedJoinedLabelReadProofV1 (exact_NumberedLabelStampReads)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem rawStamp (raw head ty k base extra : OTerm α)
    (shape : D B Γ (eqn raw (numberedTerm head ty k base extra))) :
    D B Γ (unary numberedLabelStamp (suc k) raw) := by
  let node := numberedTerm head ty k base extra
  have tag : D B Γ (unary (literal 1 5) (numeral 5) node) := literalGraph 5 ![node]
  have fields := packedNode (literal 1 5) (numeral 5) [head,ty,k,base,extra] tag
  have mark := moveUnary (header 5 5) (suc z) node raw (shape.map symm) fields.1
  have stamp := moveUnary (field 2) k node raw (shape.map symm) fields.2.2.2.1
  have tagged := makeUnary .succ (field 2) (suc k) raw k (successorValue ![k]) stamp
  exact successorBranchIntro (header 5 5) (constantZero 1) (applyUnary .succ (field 2))
    (suc k) z ![raw] mark tagged

private theorem selectedStamp (ctx ty raw k : OTerm α)
    (read : D B Γ (unary numberedLabelStamp (suc k) raw)) :
    D B Γ (unary numberedHeader (suc z) (addressTerm ctx ty raw)) ∧
    D B Γ (unary finiteLabelValue k (addressTerm ctx ty raw)) := by
  obtain ⟨bits⟩ := exact_NumberedLabelStampReads B α Γ raw k read
  let x := addressTerm ctx ty raw
  have atRaw : D B Γ (unary rawLeast raw x) := (literalAddress ctx ty raw).2.2.2
  exact ⟨makeUnary (header 5 5) rawLeast (suc z) x raw ⟨Derivation.conjunctionLeft bits⟩ atRaw,
    makeUnary (field 2) rawLeast k x raw ⟨Derivation.conjunctionRight bits⟩ atRaw⟩

theorem exact_OpenContextNumberedSameLabel : OpenContextNumberedSameLabel := by
  intro s P base T V TV baseM C Base L B α Γ ctx ty q r a b head written k lb lx rb rx
    qShape rShape qLeast rLeast
  have before := exact_NumberedLabelAtFilteredLeast s P base T V TV baseM B α Γ ctx ty q a (suc k)
    qLeast (rawStamp q head written k lb lx qShape)
  have after := exact_NumberedLabelAtFilteredLeast s P base T V TV baseM B α Γ ctx ty r b (suc k)
    rLeast (rawStamp r head written k rb rx rShape)
  have left := selectedStamp ctx ty a k before
  have right := selectedStamp ctx ty b k after
  exact exact_OpenContextLabelSame B α Γ (addressTerm ctx ty a) (addressTerm ctx ty b) k
    left.1 right.1 left.2 right.2

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextLabelProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextLabelProofV1.exact_OpenContextNumberedSameLabel
