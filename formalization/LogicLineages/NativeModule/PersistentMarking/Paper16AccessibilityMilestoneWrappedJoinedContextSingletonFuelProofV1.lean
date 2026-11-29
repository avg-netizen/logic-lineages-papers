module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPathFuelOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatHopBoundProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalApplicationSpinePrefixCoreProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonFuelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalQuotientComparisonProof (equalToNext zeroLessSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.SourceComputabilityCompletion.OriginalApplicationSpinePrefixCoreProof (successorLess)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparsePathEnvelopeTargets (hopCodeTerm)
open Paper16AccessibilityMilestoneCommonTupleStatPathFuelOpenProofV1 (exact_OpenStatPathWithinOriginalFuel)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatRowsProofV1 (exact_OpenStatRepeatZero exact_OpenStatRepeatStep)
open Paper16AccessibilityMilestoneWrappedJoinedContextSingletonFuelTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatHopBoundProofV1 (exact_OpenStatLiteralHopBound)

theorem exact_OpenContextSingletonFuel : OpenContextSingletonFuel := by
  intro C Base s B α Γ ctx ty q w r dst cap W fuel qBound rBound wBound selected wrapFuel pathFuel
  let hop := hopCodeTerm dst q w r
  let cert := singletonCertificate dst q w r
  have countBound : D B Γ (ltF (suc z) (suc (suc cap))) :=
    successorLess z (suc cap) ⟨zeroLessSuccessor cap⟩
  have hopBound := exact_OpenStatLiteralHopBound C Base s B α Γ ctx ty q w r dst cap W qBound rBound selected wBound
  have run := exact_OpenStatRepeatStep B α Γ z hop z (exact_OpenStatRepeatZero B α Γ hop)
  have certBound : D B Γ (ltF cert (suc cert)) := ⟨equalToNext (refl cert)⟩
  exact exact_OpenStatPathWithinOriginalFuel B α Γ cap W fuel (suc z) hop cert cert
    wrapFuel pathFuel countBound hopBound run certBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonFuelProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonFuelProofV1.exact_OpenContextSingletonFuel
