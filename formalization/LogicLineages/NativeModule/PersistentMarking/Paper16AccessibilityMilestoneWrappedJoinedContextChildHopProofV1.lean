module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildHopTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCarrierChildHopProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressSingletonChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalFirstHopCoreProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildHopProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open NumberedWindowInternalAtomicApplicationShapeObjectControlProof (acceptsGraph)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralCarrierChildHopProof (exact_OpenRawWithTargetIntro)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalOriginalFirstHopCoreProof
  (exact_OriginalLiteralAddressReport exact_OriginalAddressAtIntro)
open NumberedWindowInternalParameterizedAddressPositive (exact_OriginalAddressAt)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparseAddressSingletonChecks (exact_OpenSingletonCore)
open NumberedWindowInternalSparsePositiveFold (positive)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)
open Paper16AccessibilityMilestoneWrappedJoinedContextChildHopTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenContextChildHop : OpenContextChildHop := by
  intro i cv tv raw L B α Γ ctx ty q w r a b path ctxOK typeOK scalar left right held
  let R := rawWithTarget i cv tv raw L
  have ready := exact_OpenRawWithTargetIntro i cv tv raw L ctx ty q w r b
    ctxOK typeOK right held scalar
  have core := closedApply (exact_OpenSingletonCore B R L α ctx ty a b q w r)
    (andI ready (andI left right))
  have full := exact_OriginalAddressAtIntro cv tv (positive R L)
    (addressTerm ctx ty a) (singletonCertificate b q w r) (addressTerm ctx ty b) ctx ty a b
    (exact_OriginalLiteralAddressReport ctx ty a) (exact_OriginalLiteralAddressReport ctx ty b)
    ctxOK typeOK core
  rw [exact_OriginalAddressAt] at full
  rw [acceptsGraph]
  exact full

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildHopProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildHopProofV1.exact_OpenContextChildHop
