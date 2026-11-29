module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRawPositiveReportedTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoordinateChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCarrierChildHopProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicAddressReportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressSingletonChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAccessibilityRulesProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof

/-! Frozen target SHA-256 351256bb6e2b7c3250a71f5705783174996fc1ed56efad5cb62f29b203a6d094. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRawPositiveReportedProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAccessibilityRules (certificate)
open ID1Completion.InternalAccessibilityRulesProof (edgeIntroduction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalControlGraphSupportProof (headTransport)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalCoordinateChecks (exact_CertificateRules)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralCarrierChildHopProof (exact_OpenRawWithTargetIntro)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralAtomicAddressReportProof (rebuildAddress)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseAddressSingletonChecks (exact_OpenInstalledSingleton)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonInputs singletonCertificate)
open Paper16AccessibilityMilestoneSharedExchangeRawPositiveReportedTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)

attribute [local irreducible] programGraph

theorem exact_OpenActualRawPositiveReported : OpenActualRawPositiveReported := by
  intro S K W A fuel α Γ x y ctx ty q witness r a b B addrX addrY gc gt accepted sourceLeast targetLeast scalar
  let R := rawWithTarget A.scalar A.contextGuard A.typeGuard A.raw A.least
  let path := singletonCertificate b q witness r
  let direct := dCore A.scalar A.path permutation
  have fixed := rebuildAddress y ctx ty b ctx ty b addrY ⟨refl ctx⟩ ⟨refl ty⟩ ⟨refl b⟩
  have scalar' : D B Γ (unary A.scalar (suc z) (addressTerm ctx ty b)) :=
    headTransport A.scalar (suc z) y (addressTerm ctx ty b) Fin.elim0 fixed scalar
  have checked : D B Γ (programGraph R (suc z) ![ctx,ty,q,witness,r]) :=
    exact_OpenRawWithTargetIntro A.scalar A.contextGuard A.typeGuard A.raw A.least ctx ty
      q witness r b gc gt targetLeast accepted scalar'
  have inputs : D B Γ (singletonInputs A.contextGuard A.typeGuard R A.least x y
      ctx ty a b q witness r) :=
    andI addrX
      (andI addrY
        (andI gc (andI gt (andI checked (andI sourceLeast targetLeast)))))
  have singleton := exact_OpenInstalledSingleton A.scalar (jRaw A.scalar) A.contextGuard A.typeGuard
    direct R A.least fuel α x y ctx ty a b q witness r
  have supplied : D B Γ (accepts A.path x path y) := closedApply singleton inputs
  have recorded : D B Γ (certificate A.presentation false fuel x y path) :=
    (exact_CertificateRules A.scalar (jRaw A.scalar) A.path direct false fuel B α Γ x y path).2 supplied
  exact edgeIntroduction recorded

#print axioms exact_OpenActualRawPositiveReported

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRawPositiveReportedProofV1
