module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomSelectedPathTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomDispatchProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomOpenProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFrameZeroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedForwardOutputProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCarrierChildHopProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressSingletonChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomSelectedPathProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (headTransport)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparseAddressSingletonChecks (exact_OpenSingletonCore)
open NumberedWindowInternalSparsePathAdvanceTargets (actualCalls)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalLiteralLambdaChildRawRebuildProof (exact_OpenRebuildLambdaChildRaw)
open NumberedWindowInternalLiteralJoinedForwardOutputProof (exact_OpenLiteralPositiveFromFold)
open NumberedWindowInternalLiteralCarrierChildHopProof (exact_OpenRawWithTargetIntro)
open NumberedWindowInternalLiteralAtomicAddressReportProof (rebuildAddress)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomTargetsV2 (freeBottomFront freeBottomPayload)
open Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomDispatchProofV1 (exact_FreeBottomDispatch)
open Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomOpenProofV2 (exact_FreeBottomLeafOpen)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalLiteralAtomicFrameZeroProof (exact_OpenLiteralBottomTests)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (targetBottomShape)
open Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomSelectedPathTargetsV1

attribute [local irreducible] programGraph

theorem exact_SelectedFreeBottomPositive : SelectedFreeBottomPositive := by
  intro S K W A s base U T V baseM rawType leaves other Q leaf rawEq
    c α Γ x y ctx ty n before after B a b typed windowA windowB leastA leastB
    addrX addrY contextOK typeOK scalar
  let w : OTerm α := rootWitnessTerm freeBottomPayload
  let tape : Fin 3 → OTerm α := ![a,freeBottomPayload,b]
  have written : D B Γ (bit (freeBottomFront rawType leaves 7) tape) :=
    exact_FreeBottomLeafOpen rawType leaves B α Γ ty n typed
  have targetShape : D B Γ (bit targetBottomShape tape) :=
    onTape (nodeGood (literal 1 3) 1) 2 (suc z) tape (exact_OpenLiteralBottomTests ty).2
  have atLeaf : D B Γ (bit (leaf 7) tape) :=
    conjunctionAccept (freeBottomFront rawType leaves 7) targetBottomShape tape written targetShape
  have own := exact_FreeBottomDispatch leaf other B α Γ ty n atLeaf
  have raw := exact_OpenRebuildLambdaChildRaw s base T V A.typeGuard baseM leaf other
    ctx ty a w b windowA windowB own
  rw [← rawEq] at raw
  let R := rawWithTarget A.scalar A.contextGuard A.typeGuard A.raw A.least
  have placed := rebuildAddress y ctx ty after ctx ty after addrY ⟨refl ctx⟩ ⟨refl ty⟩ ⟨refl after⟩
  have scalarAt : D B Γ (unary A.scalar (suc z) (addressTerm ctx ty after)) :=
    headTransport A.scalar (suc z) y (addressTerm ctx ty after) Fin.elim0 placed scalar
  have wrapped := exact_OpenRawWithTargetIntro A.scalar A.contextGuard A.typeGuard A.raw A.least
    ctx ty a w b after contextOK typeOK leastB raw scalarAt
  obtain ⟨checked⟩ := wrapped
  obtain ⟨source⟩ := leastA
  obtain ⟨dest⟩ := leastB
  have reports : D B Γ (actualCalls R A.least ctx ty before after a w b) :=
    ⟨Derivation.conjunctionIntroduction checked (Derivation.conjunctionIntroduction source dest)⟩
  have fold := closedApply (exact_OpenSingletonCore B R A.least α ctx ty before after a w b) reports
  exact exact_OpenLiteralPositiveFromFold A.scalar A.contextGuard A.typeGuard R A.least c
    x y ctx ty before after (singletonCertificate after a w b) addrX addrY contextOK typeOK fold

#print axioms exact_SelectedFreeBottomPositive

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFreeBottomSelectedPathProofV1
