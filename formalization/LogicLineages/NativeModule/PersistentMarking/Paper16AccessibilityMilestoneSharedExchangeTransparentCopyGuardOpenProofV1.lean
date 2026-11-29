module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyOpenProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof

/-! Frozen target SHA-256 `7135a09b4cf49c4e9cea22d10d42c5b54fdfd876929039900cd1098c9a711c91`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyOpenProofV1 (exact_OpenTransparentCopyLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1 (copyRankSourceMember)
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph

theorem exact_OpenGuardedTransparentCopyLeaf : OpenGuardedTransparentCopyLeaf := by
  intro S K V old f g B α Γ k bs es source target pair member left right
  let tape : Fin 3 → OTerm α := ![source,copyPayload,target]
  let nf : OTerm α := numeral f
  let t : OTerm α := numeral (declaration g).1
  let F := copyRankSourceMember S K
  let R := transparentCopyCheck S K V
  have parsed := packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5)
    [nf,t,suc k,bs,es] (literalGraph 5 ![source])
  have atHead : D B Γ (programGraph (frameSlot 0 0) nf tape) :=
    onTape _ 0 nf tape parsed.2.1
  have good : D B Γ (bit F tape) := by
    apply compositionValue (literalMember (fixed S K).window.2) ![frameSlot 0 0]
      (suc z) tape ![nf] member
    intro i
    obtain rfl := Fin.eq_zero i
    exact atHead
  have generated : D B Γ (bit (branch F (old 3) R) tape) :=
    exact_OpenTransparentCopyLeaf S K V old f g B α Γ k bs es pair member left right
  have physical := successorBranchElim F (old 3) R (suc z) z tape good generated
  have header : D B Γ (unary (nodeGood (literal 1 3) 0) (suc z) (copyPayload : OTerm α)) :=
    (packedNode (literal 1 3) (numeral 3) [] (literalGraph 3 ![copyPayload])).1
  have payload : D B Γ (bit (guard 3 0) tape) := by
    apply compositionValue (nodeGood (literal 1 3) 0) ![.projection 1] (suc z) tape ![copyPayload] header
    intro i
    obtain rfl := Fin.eq_zero i
    exact projectionValue 1 tape
  exact successorBranchIntro F (old 3) (conjunction (guard 3 0) R) (suc z) z tape good
    (conjunctionAccept (guard 3 0) R tape payload physical)

#print axioms exact_OpenGuardedTransparentCopyLeaf

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardOpenProofV1
