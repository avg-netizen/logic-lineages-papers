module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatActualPositiveTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatActualReplayProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRawPositiveHopProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaDivisionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityDownwardSyntaxProof

/-! Frozen target SHA-256 7c3eed8e652d844936649d5901db6241dfb8ff19cf0c551db166188e8744280b. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatActualPositiveProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAccessibilityRules (edge)
open ID1Completion.InternalBetaDivisionSyntaxProof (mulRelabel)
open ID1Completion.InternalComputabilityDownwardSyntaxProof (edgeRename)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open NumberedWindowInternalFreshProbeEmitterObjectTargets (consTerm)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (moveReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneSharedExchangeRawPositiveHopProofV1 (exact_OpenActualRawPositiveHop)
open Paper16AccessibilityMilestoneSharedExchangeStatActualPositiveTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeStatActualReplayProofV1 (exact_OpenActualStatMatrixReplay)

attribute [local irreducible] programGraph typedStrictDualRaw constructorExt

private theorem addressRename {α β : Type} (ctx ty raw : OTerm α) (j : α → β) :
    (addressTerm ctx ty raw).relabel j = addressTerm (ctx.relabel j) (ty.relabel j) (raw.relabel j) := by
  simp only [addressTerm,consTerm,pairTerm,addRelabel,mulRelabel,sucRelabel,zRelabel,numeralRename]

set_option Elab.async false in
set_option maxHeartbeats 600000 in
theorem exact_OpenActualStatMatrixPositiveReplay : OpenActualStatMatrixPositiveReplay := by
  intro S K A F Decl DA R TV HV fallback origin leaves s P Tg base V Va Ann H M Pex X baseM C Q Base L U
    cv i Qc ranked leaf old headers same read rawEq reattach
    fuel α Γ arg depth srcCtx dstCtx ty q w r left right payload a b B
    tape guardOK leafOK ctxGuard typeGuard sourceLeast targetLeast scalar
  let goal := edge A.presentation false fuel (addressTerm dstCtx ty a) (addressTerm dstCtx ty b)
  apply exact_OpenActualStatMatrixReplay S K A F Decl DA R TV HV fallback origin leaves headers same read rawEq
    reattach fuel α Γ arg depth srcCtx dstCtx ty q w r left right payload goal tape guardOK leafOK
  intro β j Δ newPayload keep replay
  have gc : D B Δ (unary A.contextGuard (suc z) (dstCtx.relabel j)) := by
    simpa only [sucRelabel,zRelabel] using moveReport j Δ keep A.contextGuard (suc z) dstCtx ctxGuard
  have gt : D B Δ (unary A.typeGuard (suc z) (ty.relabel j)) := by
    simpa only [sucRelabel,zRelabel] using moveReport j Δ keep A.typeGuard (suc z) ty typeGuard
  have src := renameInto sourceLeast j Δ keep
  have dst := renameInto targetLeast j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at src dst
  have canonical : D B Δ (unary A.scalar (suc z) (addressTerm (dstCtx.relabel j) (ty.relabel j) (b.relabel j))) := by
    simpa only [sucRelabel,zRelabel,addressRename] using
      moveReport j Δ keep A.scalar (suc z) (addressTerm dstCtx ty b) scalar
  simp only [goal,edgeRename,addressRename]
  exact exact_OpenActualRawPositiveHop S K _ A fuel β Δ (dstCtx.relabel j) (ty.relabel j)
    (left.relabel j) (rootWitnessTerm newPayload) (right.relabel j)
    (a.relabel j) (b.relabel j) gc gt replay src dst canonical

#print axioms exact_OpenActualStatMatrixPositiveReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatActualPositiveProofV1
