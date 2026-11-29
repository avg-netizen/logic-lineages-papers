module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRetainedTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedForwardOutputProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCarrierChildHopProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictImageRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressSingletonChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRetainedProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (valueUnique headTransport)
open ID1Completion.InternalTagArithmeticSupportProof (refl cancelSuc)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparseAddressSingletonChecks (exact_OpenSingletonCore)
open NumberedWindowInternalSparsePathAdvanceTargets (actualCalls)
open NumberedWindowInternalLiteralLambdaChildRawRebuildProof (exact_OpenRebuildLambdaChildRaw)
open NumberedWindowInternalLiteralJoinedForwardOutputProof (exact_OpenLiteralPositiveFromFold)
open NumberedWindowInternalLiteralStrictImageRetapeProof (exact_OpenStrictRetapeTypeAndRaw)
open NumberedWindowInternalLiteralCarrierChildHopProof (exact_OpenRawWithTargetIntro)
open NumberedWindowInternalLiteralAtomicAddressReportProof (rebuildAddress)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open Paper16AccessibilityMilestoneBetaInstanceTransportRetainedTargetsV1

attribute [local irreducible] programGraph

theorem exact_RetainedBodyInstanceStep : RetainedBodyInstanceStep := by
  intro S K W A s base T V baseM U leaf other Q P rawEq
    c α Γ x y ctx ty before after a w b arg left right B
    own keepsA keepsB originalA originalB windowA windowB leastA leastB addrX addrY contextOK typeOK scalar
  obtain ⟨sameA⟩ := valueUnique U (suc left) (suc a) ![arg,a] originalA keepsA
  obtain ⟨sameB⟩ := valueUnique U (suc right) (suc b) ![arg,b] originalB keepsB
  have src := exact_OpenStrictRetapeTypeAndRaw A.least ctx ty ty left a (suc before)
    ⟨refl ty⟩ ⟨cancelSuc sameA⟩ leastA
  have dst := exact_OpenStrictRetapeTypeAndRaw A.least ctx ty ty right b (suc after)
    ⟨refl ty⟩ ⟨cancelSuc sameB⟩ leastB
  have raw := exact_OpenRebuildLambdaChildRaw s base T V A.typeGuard baseM leaf other
    ctx ty a w b windowA windowB own
  rw [← rawEq] at raw
  let R := rawWithTarget A.scalar A.contextGuard A.typeGuard A.raw A.least
  have placed := rebuildAddress y ctx ty after ctx ty after addrY ⟨refl ctx⟩ ⟨refl ty⟩ ⟨refl after⟩
  have scalarAt : D B Γ (unary A.scalar (suc z) (addressTerm ctx ty after)) :=
    headTransport A.scalar (suc z) y (addressTerm ctx ty after) Fin.elim0 placed scalar
  have wrapped := exact_OpenRawWithTargetIntro A.scalar A.contextGuard A.typeGuard A.raw A.least
    ctx ty a w b after contextOK typeOK dst raw scalarAt
  obtain ⟨checked⟩ := wrapped
  obtain ⟨source⟩ := src
  obtain ⟨dest⟩ := dst
  have reports : D B Γ (actualCalls R A.least ctx ty before after a w b) :=
    ⟨Derivation.conjunctionIntroduction checked (Derivation.conjunctionIntroduction source dest)⟩
  have fold := closedApply (exact_OpenSingletonCore B R A.least α ctx ty before after a w b) reports
  exact exact_OpenLiteralPositiveFromFold A.scalar A.contextGuard A.typeGuard R A.least c
    x y ctx ty before after (singletonCertificate after a w b) addrX addrY contextOK typeOK fold

#print axioms exact_RetainedBodyInstanceStep

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRetainedProofV1

