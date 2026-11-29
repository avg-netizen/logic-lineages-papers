module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportImageTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedForwardOutputProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCarrierChildHopProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictImageRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressSingletonChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportImageProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (valueUnique headTransport)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans cancelSuc)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparseAddressSingletonChecks (exact_OpenSingletonCore)
open NumberedWindowInternalSparsePathAdvanceTargets (actualCalls)
open NumberedWindowInternalLiteralJoinedForwardOutputProof (exact_OpenLiteralPositiveFromFold)
open NumberedWindowInternalLiteralStrictImageRetapeProof (exact_OpenStrictRetapeTypeAndRaw)
open NumberedWindowInternalLiteralCarrierChildHopProof (exact_OpenRawWithTargetIntro)
open NumberedWindowInternalLiteralAtomicAddressReportProof (rebuildAddress)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open Paper16AccessibilityMilestoneBetaInstanceTransportImageTargetsV1

attribute [local irreducible] programGraph

theorem exact_InstanceImageRawEdge : InstanceImageRawEdge := by
  intro S K W A c α Γ x y ctx ty before after left witness right B raw leastA leastB addrX addrY
    contextOK typeOK scalar
  let R := rawWithTarget A.scalar A.contextGuard A.typeGuard A.raw A.least
  have placed := rebuildAddress y ctx ty after ctx ty after addrY ⟨refl ctx⟩ ⟨refl ty⟩ ⟨refl after⟩
  have scalarAt : D B Γ (unary A.scalar (suc z) (addressTerm ctx ty after)) :=
    headTransport A.scalar (suc z) y (addressTerm ctx ty after) Fin.elim0 placed scalar
  have checked := exact_OpenRawWithTargetIntro A.scalar A.contextGuard A.typeGuard A.raw A.least
    ctx ty left witness right after contextOK typeOK leastB raw scalarAt
  obtain ⟨active⟩ := checked
  obtain ⟨source⟩ := leastA
  obtain ⟨target⟩ := leastB
  have reports : D B Γ (actualCalls R A.least ctx ty before after left witness right) :=
    ⟨Derivation.conjunctionIntroduction active (Derivation.conjunctionIntroduction source target)⟩
  have fold := closedApply (exact_OpenSingletonCore B R A.least α ctx ty before after left witness right) reports
  exact exact_OpenLiteralPositiveFromFold A.scalar A.contextGuard A.typeGuard R A.least c
    x y ctx ty before after (singletonCertificate after left witness right)
    addrX addrY contextOK typeOK fold

theorem exact_InstanceImageEquality : InstanceImageEquality := by
  intro S K W A c α Γ x y ctx ty before after left right B sameRaw leastA leastB addrX addrY
  have source := exact_OpenStrictRetapeTypeAndRaw A.least ctx ty ty left right (suc before)
    ⟨refl ty⟩ sameRaw leastA
  obtain ⟨sameClass⟩ := valueUnique A.least (suc before) (suc after) ![ctx,ty,right] source leastB
  obtain ⟨placedA⟩ := rebuildAddress x ctx ty before ctx ty after addrX
    ⟨refl ctx⟩ ⟨refl ty⟩ ⟨cancelSuc sameClass⟩
  obtain ⟨placedB⟩ := rebuildAddress y ctx ty after ctx ty after addrY
    ⟨refl ctx⟩ ⟨refl ty⟩ ⟨refl after⟩
  exact ⟨trans placedA (symm placedB)⟩

#print axioms exact_InstanceImageRawEdge
#print axioms exact_InstanceImageEquality

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportImageProofV1
