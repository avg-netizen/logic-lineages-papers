module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildCallsTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRawOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressSingletonChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof

/-! Frozen target SHA-256 61ed310b4b5a645147ea803731921f12220655461923e3c2ad5b529db82aed71. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildCallsProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro)
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralCarrierChildHopProof (exact_OpenRawWithTargetIntro)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalOriginalFirstHopCoreProof
  (exact_OriginalLiteralAddressReport exact_OriginalAddressAtIntro)
open NumberedWindowInternalParameterizedAddressPositive (exact_OriginalAddressAt)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparseAddressSingletonChecks (exact_OpenSingletonCore)
open NumberedWindowInternalSparsePositiveFold (positive)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (nonStatRaw statChildPath)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawOpenProofV1 (exact_StatRawOpen)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)
open Paper16AccessibilityMilestoneWrappedJoinedStatChildCallsTargetsV2

attribute [local irreducible] programGraph

theorem exact_OpenStatChildCalls : OpenStatChildCalls := by
  intro i cv tv test old L B α Γ ctx ty q w r a b validCtx validTy validDst left right nonStat held
  let xs : Fin 5 → OTerm α := ![ctx,ty,q,w,r]
  let R := rawWithTarget i cv tv (nonStatRaw old) L
  have inherited := (((exact_StatRawOpen cv tv test old B α Γ xs).1) held).1
  have core : D B Γ (programGraph (nonStatRaw old) (suc z) xs) :=
    zeroBranchIntro (rawRootAt 4 1) old (constantZero 5) (suc z) xs nonStat inherited
  have selected := exact_OpenRawWithTargetIntro i cv tv (nonStatRaw old) L ctx ty q w r b
    validCtx validTy right core validDst
  exact andI selected (andI left right)

#print axioms exact_OpenStatChildCalls

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildCallsProofV1
